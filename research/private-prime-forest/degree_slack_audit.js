const C=d=>d*(d-1)/2;
const p=d=>C(d)%2===0?1:0;
const delta=d=>(d-13)*(d-14)/2;
const sigma=d=>p(d)-(1-(d-13)-delta(d));
const allowed=[];
for(let d=0;d<=64;d++){
 if(delta(d)<0||sigma(d)<0)throw Error('negative slack');
 if(6*delta(d)+sigma(d)<=108)allowed.push(d);
}
if(JSON.stringify(allowed)!==JSON.stringify(Array.from({length:11},(_,i)=>i+8)))throw Error('degree interval');
const profile=Array.from({length:64},(_,i)=>i<38?[13,164]:[14,i<56?170:171]);
const add=f=>profile.reduce((a,x)=>a+f(x),0);
if(add(([d,w])=>d)!==858||add(([d,w])=>w)!==2*add(([d,w])=>C(d)))throw Error('pool');
for(let [d,w] of profile){
 const t3=w-126,t2=63-t3;
 if(t3<0||t2<0||2*t3>C(d)-1||2*w>251+C(d))throw Error('star');
}
console.log(JSON.stringify({allowed,degreeSum:add(x=>x[0]),wedgeSum:add(x=>x[1]),profile:[[38,13,164],[18,14,170],[8,14,171]]}));
