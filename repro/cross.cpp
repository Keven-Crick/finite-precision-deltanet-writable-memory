#include <initializer_list>
#include <bit>
#include <cstdint>
#include <cassert>
#include <cmath>
#include <cfenv>
#include <cstdio>
#include <limits>
static_assert(std::numeric_limits<float>::is_iec559 && sizeof(float)==4);
float bf(float x){auto w=std::bit_cast<uint32_t>(x);return std::bit_cast<float>((w+32767+((w>>16)&1))&0xffff0000u);}
void account(const char* label,long p,long q,long a,long b){assert(p==a&&q==b);printf("%s %ld / %ld = %.9f\n",label,p,q,double(p)/q);}
int main(){
 assert(std::fegetround()==FE_TONEAREST);
 constexpr float u=1-0x1p-23f, U=0x1p-43f, beta=0x1p-33f;
 float reset=std::fma(-255.f,u,255.f*u), rnd=154*u+std::fma(43.f,u,-197*u);
 assert(reset==-0x1p-23f && rnd==0x1p-16f && std::round(reset)==0 && std::round(rnd)==0);
 int count=0;
 for(int i=0;i<256;++i)for(int j=0;j<256;++j){
   float x=(i+1)*U,v=bf((j-i)*0x1p-10f),d=beta*v-beta*x;
   assert(x+d==(j+1)*U && x+beta*(v-x)==(j+1)*U);
   float q=u/16;
   for(float r:{q*x+q*d,std::fma(q,d,q*x),std::fma(q,x,q*d)}){
     const float data=bf(r),ballast=bf(q*1024);
     float rms=std::sqrt((2*ballast*ballast+124*data*data)/128+1.e-6f);
     assert(rms==8 && bf(data/rms)*0x1p50f-1==j);
   }
   ++count;
 }
 printf("reset=%a random=%a pairs=%d (three orders)\n",reset,rnd,count);
 long h=128*128*4,p=127*124,n=32*30,raw=h*n;
 long typed=32*127*(20*(124/24)*24+4*(124/4)*4+6*(124/16)*16);
 account("matrix",h,p,65536,15748);
 account("port",raw,p*n,62914560,15118080);
 account("typed",raw,typed,62914560,14500352);
 long lanes=n*6*5;
 account("native",6*raw,6*n*p,377487360,90708480);
 account("workspace",6*raw,lanes*1024*3,377487360,88473600);
 account("records",6*raw,lanes*1017*3,377487360,87868800);
 // Four observed occupancies in bytes from archived PyTorch/CUDA and native C++ receipts, not a new stress run.
 account("live",6*raw,41181120+9556350+10356906+19304100,377487360,80398476);
 long shared=2*(2048*(8192+4096+4096+64)+8192*4+128+64),conv=30*8192*4*2;
 assert(shared==67436928 && conv==1966080);
 account("one-session",raw+shared+conv,typed,132317568,14500352);
 assert(64*p*256==3937*h && 128*p*128==3937*h);
}
