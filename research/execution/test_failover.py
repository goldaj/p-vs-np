from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from failover import Coordinator, Desktop, HEARTBEAT_TTL, STEP_TIMEOUT


class FailoverTest(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name) / "work.sqlite"
        self.c = Coordinator(self.path)
        self.task = "sample"

    def route(self, time, desktop=None):
        return self.c.route(self.task, time, desktop)

    def complete(self, assignment, t, cp, **kw):
        return self.c.complete_step(self.task, assignment.fence,
                                    assignment.worker, t, cp, **kw)

    def test_outage_and_return_keep_checkpoint_and_reject_late_result(self):
        a = self.route(10, Desktop("boot-1", 10, True))
        self.assertEqual(a.worker, "desktop")
        self.assertTrue(self.complete(a, 11, "proof-v1"))
        b = self.route(12, Desktop("boot-1", 12, True))
        self.assertEqual(b.checkpoint, "proof-v1")
        self.c = Coordinator(self.path)
        c = self.route(12 + HEARTBEAT_TTL, Desktop("boot-1", 12, True))
        self.assertEqual((c.worker, c.checkpoint), ("cloud", "proof-v1"))
        self.assertFalse(self.complete(b, 103, "stale"))
        self.assertEqual(self.route(104, Desktop("boot-2", 104, True)), c)
        self.assertTrue(self.complete(c, 105, "proof-v2"))
        d = self.route(106, Desktop("boot-2", 106, True))
        self.assertEqual((d.worker, d.checkpoint), ("desktop", "proof-v2"))

    def test_quota_block_switches_despite_online_pc(self):
        a = self.route(10, Desktop("boot", 10, True))
        b = self.route(11, Desktop("boot", 11, False))
        self.assertEqual(b.worker, "cloud")
        self.assertFalse(self.complete(a, 12, "late"))

    def test_expired_steps_are_retried_and_not_accepted(self):
        a = self.route(10, Desktop("boot", 10, True))
        self.assertFalse(self.complete(a, 10 + STEP_TIMEOUT, "late"))
        b = self.route(10 + STEP_TIMEOUT, Desktop("boot", 10 + STEP_TIMEOUT, True))
        self.assertEqual(b.worker, "cloud")
        self.assertGreater(b.fence, a.fence)

    def test_done_is_terminal(self):
        a = self.route(10)
        self.assertTrue(self.complete(a, 11, "final", done=True))
        self.assertFalse(self.complete(a, 12, "duplicate"))
        self.assertIsNone(self.route(13, Desktop("boot", 13, True)))

    def test_concurrent_poll_yields_only_one_fence(self):
        with ThreadPoolExecutor(max_workers=8) as pool:
            result = list(pool.map(lambda _: self.route(10), range(24)))
        self.assertEqual(len(set(result)), 1)

    def test_unknown_or_future_health_goes_cloud(self):
        self.assertEqual(self.route(10, Desktop("boot", 11, True)).worker, "cloud")

    def test_reboot_invalidates_old_desktop_assignment(self):
        a = self.route(10, Desktop("boot-1", 10, True))
        b = self.route(11, Desktop("boot-2", 11, True))
        self.assertEqual(b.worker, "desktop")
        self.assertGreater(b.fence, a.fence)
        self.assertFalse(self.complete(a, 12, "old-session"))


if __name__ == "__main__":
    unittest.main()
