"""Persistent execution routing for bounded, side-effect-free proof work.

Run on the coordinator only. Workers must not have OpenGoat credentials.
"""
from contextlib import contextmanager, closing
from dataclasses import dataclass
import sqlite3

HEARTBEAT_TTL = 90
STEP_TIMEOUT = 600


@dataclass(frozen=True)
class Desktop:
    session: str
    observed_at: int
    usable: bool

    def ready(self, now):
        return bool(self.session and self.usable and
                    0 <= now - self.observed_at < HEARTBEAT_TTL)


@dataclass(frozen=True)
class Assignment:
    worker: str
    fence: int
    checkpoint: str
    expires_at: int


class Coordinator:
    def __init__(self, path):
        self.path = path
        with self._transaction() as db:
            db.execute("""CREATE TABLE IF NOT EXISTS work (
                task TEXT PRIMARY KEY, checkpoint TEXT NOT NULL DEFAULT '',
                fence INTEGER NOT NULL DEFAULT 0, worker TEXT NOT NULL DEFAULT '',
                session TEXT NOT NULL DEFAULT '', expires INTEGER NOT NULL DEFAULT 0,
                closed INTEGER NOT NULL DEFAULT 0)""")

    @contextmanager
    def _transaction(self):
        with closing(sqlite3.connect(self.path, timeout=10)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            yield db

    def route(self, task, now, desktop=None):
        """Return the current assignment; only dispatch a previously unseen fence.

        task is an internal workstream ID, not an OpenGoat reservation.
        now and observed_at are timestamps stamped by the coordinator.
        """
        ready = desktop is not None and desktop.ready(now)
        with self._transaction() as db:
            db.execute("INSERT OR IGNORE INTO work(task) VALUES (?)", (task,))
            cp, fence, worker, session, expires, closed = db.execute(
                "SELECT checkpoint,fence,worker,session,expires,closed FROM work WHERE task=?",
                (task,)).fetchone()
            if closed:
                return None
            if now < expires and (worker == "cloud" or
                                  (worker == "desktop" and ready and session == desktop.session)):
                return Assignment(worker, fence, cp, expires)
            # If the desktop timed out, retry this chunk on cloud even if the
            # desktop still reports healthy. A later chunk may return to desktop.
            timed_out = worker == "desktop" and now >= expires
            worker = "desktop" if ready and not timed_out else "cloud"
            session = desktop.session if worker == "desktop" else ""
            expires, fence = now + STEP_TIMEOUT, fence + 1
            db.execute("UPDATE work SET fence=?,worker=?,session=?,expires=? WHERE task=?",
                       (fence, worker, session, expires, task))
            return Assignment(worker, fence, cp, expires)

    def complete_step(self, task, fence, worker, now, checkpoint, *, done=False):
        """Accept only a current result, once. checkpoint is a durable artifact ID."""
        if not checkpoint or not isinstance(checkpoint, str):
            raise ValueError("checkpoint must identify an already durable artifact")
        with self._transaction() as db:
            result = db.execute(
                """UPDATE work SET checkpoint=?,worker='',session='',expires=0,closed=?
                   WHERE task=? AND fence=? AND worker=? AND worker!=''
                   AND expires>? AND closed=0""",
                (checkpoint, int(done), task, fence, worker, now))
            return result.rowcount == 1
