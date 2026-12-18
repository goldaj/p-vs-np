/* Rebuild the closed AG25 boxes and the residual-demand panel, no floating point. */
"use strict";
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022848,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const ALL=(1<<30)-1,A=[0,1,5,6,13,23],B=[5,8,13,20],E=[5,16],Z=M.map(x=>ALL^x);
function cols(R){return R.reduce((c,i)=>c&Z[i],ALL);}
function pc(n){let c=0;for(;n;n&=n-1)c++;return c;}
function gen(){
 const columnMasks=new Set([ALL]);for(const r of Z)for(const c of [...columnMasks])if(c&r)columnMasks.add(c&r);
 const boxes=[];for(const c of columnMasks){let r=0;for(let i=0;i<25;i++)if((Z[i]&c)===c)r|=1<<i;if(r)boxes.push([r,c]);}
 return boxes;
}
function genDFS(){
 const seen=new Set();let visits=0;
 function dfs(i,c){for(let j=i;j<25;j++){const v=c&Z[j];visits++;if(v){seen.add(v);dfs(j+1,v);}}}
 dfs(0,ALL);return {seen,visits};
}
function demand(r,c){
 const d=[];
 for(let i=0;i<25;i++){
  let covered=0,vis=r>>i&1;
  for(const R of [A,B,E])if(R.includes(i)){covered|=cols(R);vis++;}
  if(r>>i&1)covered|=c;
  for(let j=0;j<30;j++)if(Z[i]>>j&1)d.push(1-(covered>>j&1));
  d.push(Math.max(0,3-vis));
 }
 for(let j=0;j<30;j++){let v=c>>j&1;for(const R of [A,B,E])v+=cols(R)>>j&1;d.push(Math.max(0,3-v));}
 return d;
}
if(require.main===module){
 const boxes=gen(), dfs=genDFS(), choices=boxes.filter(([r,c])=>pc(r)===4&&(r>>2&1)&&(c>>18&1));
 if(boxes.length!==362765||dfs.seen.size!==boxes.length||boxes.some(([,c])=>!dfs.seen.has(c))||choices.length!==969)throw Error("box census");
 const hist={},coords=cols(A); let min=Infinity, arg=null;
 for(const [r,c] of choices){const d=demand(r,c);let k=0,cell=0,row=0,col=0;for(let i=0;i<25;i++){for(let j=0;j<30;j++)if(Z[i]>>j&1)cell+=d[k++];row+=d[k++];}for(let j=0;j<30;j++)col+=d[k++];const h=[cell,row,col].join("/");hist[h]=(hist[h]??0)+1;if(cell<min){min=cell;arg=[r,c,row,col];}}
 console.log(JSON.stringify({boxes:boxes.length,dfs_visits:dfs.visits,choices:choices.length,distinct_aggregate_triples:Object.keys(hist).length,min_cell_demand:min,arg},null,2));
}
module.exports={gen,demand};
