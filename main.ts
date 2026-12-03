import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',{max:mx,min:mn,log:lg,exp:ex,abs:ab}=Math,F=Float64Array;
let G=1e6;
const D=c=>{const k=c.length,o=[0];for(let j=0;j<k;j++)o.push(o[j]+c[j]+1);const S=o[k]+1,f=new Int32Array(S).fill(-1),e=new Int32Array(S).fill(-1),a=new Uint8Array(S);for(let j=0;j<=k;j++)for(let t=0;t<=(j<k?c[j]:0);t++){const s=o[j]+t;if(j<k&&t<c[j])f[s]=s+1;if(!t)e[s]=s;else if(j<k&&t==c[j])e[s]=o[j+1]}a[o[k]]=1;if(k)a[o[k-1]+c[k-1]]=1;return[S,f,e,a]};
const M=(w,d,n)=>{const S=d[0],F1=new F((n+1)*S),B=new F((n+1)*S),m=new F(n*2);F1[0]=1;for(let i=0;i<n;i++){let s=0;for(let q=0;q<S;q++){const v=F1[i*S+q];if(v){if(d[1][q]>=0)F1[(i+1)*S+d[1][q]]+=v*w[i*2+1];if(d[2][q]>=0)F1[(i+1)*S+d[2][q]]+=v*w[i*2]}}for(let q=0;q<S;q++)s+=F1[(i+1)*S+q];if(s)for(let q=0;q<S;q++)F1[(i+1)*S+q]/=s}for(let q=0;q<S;q++)B[n*S+q]=d[3][q];for(let i=n-1;i>=0;i--){let s=0;for(let q=0;q<S;q++){let v=0;if(d[1][q]>=0)v+=w[i*2+1]*B[(i+1)*S+d[1][q]];if(d[2][q]>=0)v+=w[i*2]*B[(i+1)*S+d[2][q]];B[i*S+q]=v;s+=v}if(s)for(let q=0;q<S;q++)B[i*S+q]/=s}for(let i=0;i<n;i++)for(let q=0;q<S;q++){const v=F1[i*S+q];if(v){if(d[1][q]>=0)m[i*2+1]+=v*w[i*2+1]*B[(i+1)*S+d[1][q]];if(d[2][q]>=0)m[i*2]+=v*w[i*2]*B[(i+1)*S+d[2][q]]}}return m};
function solve(W,H,rc,cc){const N=W*H,L=[],cl=new Int32Array(N*2),cp=new Int32Array(N*2);
for(let y=0;y<H;y++){const c=[];for(let x=0;x<W;x++){const i=y*W+x;c.push(i);cl[i*2]=L.length;cp[i*2]=x}L.push([c,D(rc[y]),new F(W)])}
for(let x=0;x<W;x++){const c=[];for(let y=0;y<H;y++){const i=y*W+x;c.push(i);cl[i*2+1]=L.length;cp[i*2+1]=y}L.push([c,D(cc[x]),new F(H)])}
let ft=0;for(const c of rc)for(const v of c)ft+=v;
const pr=lg(ft/(N-ft)),w=new F(mx(W,H)*2),be=new F(N),sn=[];
const upd=li=>{const[c,d,ms]=L[li],n=c.length;for(let t=0;t<n;t++){const i=c[t],o=cl[i*2]==li?1:0,e=ex(mx(-30,mn(30,L[cl[i*2+o]][2][cp[i*2+o]]+pr)));w[t*2]=1/(1+e);w[t*2+1]=e/(1+e)}const m=M(w,d,n);for(let t=0;t<n;t++)ms[t]=.5*ms[t]+.5*mx(-30,mn(30,lg(((m[t*2+1]+1e-300)/w[t*2+1])/((m[t*2]+1e-300)/w[t*2]))))};
for(let it=0;it<60;it++){for(let li=0;li<L.length;li++)upd(li);if(it==14||it==24||it==39||it==59){for(let i=0;i<N;i++)be[i]=L[cl[i*2]][2][cp[i*2]]+L[cl[i*2+1]][2][cp[i*2+1]]+pr;sn.push(F.from(be))}}
const gr=new Int8Array(N),tr=[],ca=new Map(),lw=new F(mx(W,H)*2),out=new Int8Array(mx(W,H));
const setC=(i,v)=>{tr.push(i);gr[i]=v},undo=mk2=>{while(tr.length>mk2)gr[tr.pop()]=0};
const sl=li=>{const[c,d]=L[li],n=c.length;let key=li+':';for(let t=0;t<n;t++){key+=gr[c[t]];lw[t*2]=gr[c[t]]==1?0:1;lw[t*2+1]=gr[c[t]]==2?0:1}const h=ca.get(key);if(h!==undefined){if(h===null)return false;for(let t=0;t<n;t++)out[t]=h[t]}else{G-=11;const m=M(lw,d,n);for(let t=0;t<n;t++){const cE=m[t*2]>0,cF=m[t*2+1]>0;if(!cE&&!cF){ca.set(key,null);return false}out[t]=cF&&cE?gr[c[t]]:cF?1:2}ca.set(key,Int8Array.from(out.subarray(0,n)))}const ch=[];for(let t=0;t<n;t++)if(!gr[c[t]]&&out[t]){setC(c[t],out[t]);ch.push(c[t])}return ch};
const prop=dy=>{const q=[...dy],inQ=new Uint8Array(L.length);for(const d of dy)inQ[d]=1;while(q.length){const li=q.pop();inQ[li]=0;const ch=sl(li);if(ch===false)return false;for(const i of ch)for(let o=0;o<2;o++){const ol=cl[i*2+o];if(ol!=li&&!inQ[ol]){inQ[ol]=1;q.push(ol)}}}return true};
let nd=0,cap=2000;
const se=dy=>{if(++nd>cap||--G<0)return false;if(!prop(dy))return false;let bs=-1,ba=-1;for(let i=0;i<N;i++)if(!gr[i]){const a=ab(be[i]);if(a>ba){ba=a;bs=i}}if(bs<0)return true;const f=be[bs]>0?1:2;for(const v of[f,3-f]){const mk2=tr.length;setC(bs,v);if(se([cl[bs*2],cl[bs*2+1]]))return true;undo(mk2);if(nd>cap)return false}return false};
let ok=false;
for(const cp2 of[2000,8000,20000]){cap=cp2;for(let s=0;s<sn.length&&!ok&&G>0;s++){nd=0;while(tr.length)gr[tr.pop()]=0;be.set(sn[s]);ok=se(L.map((_,i)=>i))}if(ok||G<=0)break}
if(!ok)for(let i=0;i<N;i++)if(!gr[i])gr[i]=be[i]>0?1:2;
return gr}
for(const id of rd(I).sort()){const ls=rf(join(I,id,'puzzle.txt'),'utf8').trim().split('\n'),[W,H]=ls[0].split(' ').map(Number),cu=l=>l.trim()=='0'?[]:l.trim().split(' ').map(Number),gr=solve(W,H,ls.slice(1,1+H).map(cu),ls.slice(1+H,1+H+W).map(cu)),rw=[];for(let y=0;y<H;y++){let s='';for(let x=0;x<W;x++)s+=gr[y*W+x]==1?'#':'.';rw.push(s)}mk(join(O,id),{recursive:true});wf(join(O,id,'solution.txt'),rw.join('\n')+'\n')}
