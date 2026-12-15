/* 只发现候选乘子。解释和验收在有理数检查器中完成。 */
#include <math.h>
#define N 15
#define MAX 260
static const double scale[N]={1,4,4,1,1,1,3,3,12,1,1,1,4,1,1};
int propose(int n, double *a, double *x, double *w){
    if(n>MAX) return 0;
    double T[MAX+1][N+1];
    int I[N+1],B[MAX+1],r=0,c=N;
    for(int j=1;j<=N;j++) I[j]=j-1;
    for(int i=0;i<=n;i++){
        B[i]=i+N;
        for(int j=0;j<N;j++) T[i][j]=i==n?0:(j?a[i*N+j]*scale[j]-a[i*N]:a[i*N]);
        T[i][N]=1;
        if(T[i][0]<T[r][0]) r=i;
    }
    if(T[r][0]>=0)return 0;
    for(int it=0;it<450;it++){
        double z=-T[r][c];T[r][c]=-1;
        for(int j=0;j<=N;j++)T[r][j]/=z;
        for(int i=0;i<=n;i++) if(i!=r && T[i][c]!=0){
            double y=T[i][c];T[i][c]=0;
            for(int j=0;j<=N;j++) T[i][j]+=y*T[r][j];
        }
        int t=B[r];B[r]=I[c];I[c]=t;
        c=0;
        for(int j=1;j<=N;j++) if(T[n][j]<-1e-11 && (!c || T[n][j]<T[n][c])) c=j;
        if(!c){
            for(int i=0;i<n;i++) if(B[i]<N-1){
                x[B[i]+1]=T[i][0]*scale[B[i]+1];
                x[0]-=T[i][0];
            }
            for(int j=1;j<=N;j++) if(I[j]>=N) w[I[j]-N]=T[n][j];
            x[N]=T[n][0];return 1;
        }
        r=-1;
        for(int i=0;i<n;i++) if(T[i][c]<-1e-11 && (r<0 ||
            -T[i][0]/T[i][c]<-T[r][0]/T[r][c]-1e-12))r=i;
        if(r<0)return 0;
    }
    return 0;
}
