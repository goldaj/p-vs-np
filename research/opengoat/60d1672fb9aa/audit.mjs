import assert from 'node:assert/strict';
function run(path, oracle, T, initial=[]) {
 let q=[...initial], age=0, pushes=0, qs=[], answer=null, halt=false;
 for (const op of path) {
  if (halt || age===T) break;
  age++;
  if(op==='0'||op==='1') {q.unshift(op);pushes++;}
  else if(op==='pop') q.shift();
  else if(op==='ask'){
   const word=[...q].reverse().join('');
   answer=oracle.has(word);qs.push([word,answer]);q=[];
  } else if(op==='halt') halt=true;
 }
 assert(qs.reduce((x,[s])=>x+s.length,0)<=initial.length+pushes);
 return {age,qs,halt,accept:halt&&answer===true,q};
}
const A=new Set(['01']);
const p=['0','1','ask','halt'];
assert.deepEqual(run(p,A,2).qs,[]);
assert.deepEqual(run(p,A,3).qs,[['01',true]]);
assert.equal(run(p,A,3).halt,false);
assert.equal(run(p,A,4).accept,true);
assert.deepEqual(run(['0','1','ask','ask','0','1','ask'],A,7).qs,[['01',true],['',false],['01',true]]);
assert.deepEqual(run(['1','pop',...p],A,6).qs,[['01',true]]);
assert.equal(run(p,new Set(),4).accept,false);
let cases=0;
function all(path=[]){
 for(let T=0;T<=path.length;T++){
  run(path,A,T,['1']);
  cases++;
 }
 if(path.length<7)for(const op of ['0','1','pop','ask'])all([...path,op]);
}
all();console.log({cases});
