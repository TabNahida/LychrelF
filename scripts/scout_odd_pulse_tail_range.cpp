// Exploratory pulse-tail range scan. This is not an all-base proof.
// The normalized quotient is independently replayed on selected raw controls.
// Compile with: g++ -O3 -std=c++17 scripts/scout_odd_pulse_tail_range.cpp -o /tmp/odd-pulse-range
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using I = int64_t;
using Q = std::array<I,4>;
struct Ref { I c,d,r; bool ok; };
Ref ref(I m,I w) {
 if (1<=w && w<=m+1) return {1,0,w-2,true};
 if (m+3<=w && w<=2*m+3) return {1,1,w-3,true};
 if (2*m+6<=w && w<=3*m+6) return {0,0,w-2*m-6,true};
 if (3*m+8<=w && w<=4*m+8) return {0,1,w-2*m-7,true};
 return {0,0,0,false};
}
void append(I b,Q q,I y,std::vector<Q>& out) {
 I a=q[0],d=q[1],e=q[2],r=q[3];
 I R=y-r;
 if(R < -1 || R>b)return;
 if(R==-1)R=b; else if(R==b)R=-1;
 for(I f=0;f<=1;f++) {
  if(r-e+f<0 || r-e+f>=b)continue;
  I E=R==b?1:(R==-1?0:f);
  if((R==b && f!=0)||(R==-1 && f!=1))continue;
  I s=R-E+b*f;
  if(s+e-b*E<0 || s+e-b*E>=b)continue;
  if(!((0<=R-E && R-E<b)||(0<=R-E+1 && R-E+1<b)))continue;
  for(I A=0;A<=1;A++)for(I D=0;D<=1;D++) {
   I xx=s-a-D+b*(A+d);if(xx%2)continue;
   I x=xx/2,u=x+a-b*A,v=x+D-b*d;
   if(0<=x && x<=2*b-2 && 0<=u && u<b && 0<=v && v<b)out.push_back({A,D,E,R});
  }
 }
}

struct Record {
 I base, phase=2, first_outer_endpoint=-1, maximum_rows=2, first_target_boundary=-1, columns=0, first_boundary_phase=-1, first_boundary_mask=0, maximum_rows_before_boundary=2;
 std::string status="column_cap";
};
void write_record(std::ostream& out, const Record& r) {
 out<<"{\"base\":"<<r.base<<",\"status\":\""<<r.status<<"\",\"phase\":"<<r.phase
    <<",\"first_outer_endpoint\":"<<r.first_outer_endpoint<<",\"maximum_rows\":"<<r.maximum_rows
    <<",\"first_boundary_phase\":"<<r.first_boundary_phase<<",\"first_boundary_mask\":"<<r.first_boundary_mask<<",\"maximum_rows_before_boundary\":"<<r.maximum_rows_before_boundary
    <<",\"first_target_boundary\":"<<r.first_target_boundary<<",\"columns\":"<<r.columns<<"}";
}
void write_layer(std::ostream& out,I phase,I w,I a,I d,const std::vector<Q>& states) {
 out<<"{\"phase\":"<<phase<<",\"coordinate\":"<<w<<",\"inner_first\":["<<a<<","<<d<<"],\"states\":[";
 bool comma=false;for(auto q:states){if(comma)out<<",";comma=true;out<<"["<<q[0]<<","<<q[1]<<","<<q[2]<<","<<q[3]<<"]";}out<<"]}";
}
Record scout(I b,I cap,bool trace) {
 Record r;r.base=b;
 I m=b/2,N=2*b+7,w=N-3,a=0,d=0;
 std::vector<Q>states={{1,0,0,(m-1)/2},{1,0,1,(m-1)/2}};
 if(trace){std::cout<<"{\"layers\":[";write_layer(std::cout,2,w,a,d,states);}
 for(;r.columns<cap;) {
  I wj=(4*w)%N; Ref jr=ref(m,wj);
  if(r.first_target_boundary<0 && jr.ok && jr.c==jr.d && jr.r==m)r.first_target_boundary=r.phase;
  I wn=(N-2*w%N)%N;Ref rr=ref(m,wn);
  if(!rr.ok){r.status="reference_gap";r.phase++;break;}
  if(rr.r<=0 || rr.r>=2*m){r.status="reference_endpoint";r.phase++;break;}
  I A=d,D=((rr.r-a)%2+2)%2,C=(rr.r-a-D)/2+b*d;
  std::vector<Q>next;
  for(auto q:states){append(b,q,C,next);append(b,q,C+m,next);}
  std::sort(next.begin(),next.end());next.erase(std::unique(next.begin(),next.end()),next.end());
  ++r.phase;++r.columns;
  if(r.first_outer_endpoint<0)for(auto q:next)if(q[3]==-1 || q[3]==b){r.first_outer_endpoint=r.phase;break;}
  if(r.first_boundary_phase<0) {
   for(auto q:next){if(q[3]==-1)r.first_boundary_mask|=1;if(q[3]==0)r.first_boundary_mask|=2;if(q[3]==b-1)r.first_boundary_mask|=4;if(q[3]==b)r.first_boundary_mask|=8;}
   if(r.first_boundary_mask)r.first_boundary_phase=r.phase;
   else r.maximum_rows_before_boundary=std::max<I>(r.maximum_rows_before_boundary,next.size());
  }
  r.maximum_rows=std::max<I>(r.maximum_rows,next.size());
  states=std::move(next);w=wn;a=A;d=D;
  if(trace){std::cout<<",";write_layer(std::cout,r.phase,w,a,d,states);}
  if(states.empty()){r.status="empty";break;}
 }
 if(trace){std::cout<<"],\"record\":";write_record(std::cout,r);std::cout<<"}\n";}
 return r;
}
int main(int argc,char**argv){
 bool trace=argc==3 && std::string(argv[1])=="--trace";
 I upper=trace?std::stoll(argv[2]):(argc>1?std::stoll(argv[1]):100000000),cap=10000;
 if(upper<55 || upper>100000000){std::cerr<<"parameter must lie in [55,100000000]\n";return 2;}
 if(trace){if(upper%8!=7)return 2;scout(upper,cap,true);return 0;}
 std::map<std::string,I>counts;std::map<I,I>histogram;
 I maxphase=0,endpoint_count=0,target_count=0,totalcolumns=0,total=0,boundary_count=0,maximum_preboundary_rows=0;
 std::vector<Record>special,maxrecords;
 for(I b=55;b<=upper;b+=8) {
  Record r=scout(b,cap,false);++total;++counts[r.status];++histogram[r.phase];totalcolumns+=r.columns;
  if(r.first_outer_endpoint>=0)++endpoint_count;
  if(r.first_boundary_phase>=0)++boundary_count;
  maximum_preboundary_rows=std::max<I>(maximum_preboundary_rows,r.maximum_rows_before_boundary);
  if(r.first_target_boundary>=0)++target_count;
  if(r.phase>maxphase){maxphase=r.phase;maxrecords.push_back(r);}
  if(r.status!="empty" || r.first_boundary_phase>=0 || r.first_target_boundary>=0)special.push_back(r);
 }
 std::cout<<"{\"schema\":\"odd-pulse-tail-range-scout-v1\",\"lower_base\":55,\"upper_base\":"<<upper
  <<",\"stride\":8,\"column_cap\":"<<cap<<",\"parameter_count\":"<<total<<",\"processed_columns\":"<<totalcolumns
  <<",\"first_boundary_controls\":"<<boundary_count<<",\"maximum_rows_before_any_boundary\":"<<maximum_preboundary_rows
  <<",\"outer_endpoint_controls\":"<<endpoint_count<<",\"target_boundary_survivors\":"<<target_count
  <<",\"full_range_independently_replayed\":false,\"uniform_extinction_asserted\":false,\"status_counts\":{";
 bool comma=false;for(auto kv:counts){if(comma)std::cout<<",";comma=true;std::cout<<"\""<<kv.first<<"\":"<<kv.second;}
 std::cout<<"},\"terminal_phase_histogram\":{";comma=false;
 for(auto kv:histogram){if(comma)std::cout<<",";comma=true;std::cout<<"\""<<kv.first<<"\":"<<kv.second;}
 std::cout<<"},\"successive_delay_records\":[";comma=false;
 for(auto r:maxrecords){if(comma)std::cout<<",";comma=true;write_record(std::cout,r);}
 std::cout<<"],\"special_controls\":[";comma=false;
 for(auto r:special){if(comma)std::cout<<",";comma=true;write_record(std::cout,r);}
 std::cout<<"]}\n";
}
