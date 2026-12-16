for(let N=1;N<=40;N++) for(let a=0;a<2*N;a++) for(let b=a+1;b<=2*N;b++){
 const inside=x=>a<=x&&x<b;
 const cut=Array.from({length:N},(_,i)=>inside(i)!==inside(i+N)).filter(Boolean).length;
 if(cut!==Math.min(b-a,2*N-(b-a)))throw new Error(JSON.stringify({N,a,b,cut}));
}
console.log("Matching interval cut verified for N=1..40.");
