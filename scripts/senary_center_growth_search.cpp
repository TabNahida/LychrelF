// Exhaustive radial-center search with exact base-six digit-array arithmetic.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
const int patterns[3][24] = {
    {1,0,9,3,0,1,5,6,6,7,7,9,10,9,6,7,10,10,6,3,3,4,2,6},
    {3,4,2,3,2,3,8,6,3,6,8,7,8,8,5,6,9,10,6,3,3,4,2,6},
    {2,5,7,5,5,6,1,7,4,4,2,5,5,2,1,2,5,8,6,3,3,4,2,6}
};
bool plateau(vector<int>& value) {
    const int width = value.size();
    int carry = 1;
    vector<int> h(width), output(width+1);
    for (int i=0; i<width; ++i) {
        const int sum = value[i]+value[width-1-i]+carry;
        h[i] = sum%6;
        carry = sum/6;
    }
    if (carry) return false;
    for (int i=0; i<width; ++i) {
        const int sum = h[i]+h[width-1-i]+carry;
        output[i] = sum%6;
        carry = sum/6;
    }
    output[width] = carry;
    value.swap(output);
    return true;
}
int main(int argc, char** argv) {
    int max_width = 8;
    try {
        if (argc > 2) throw invalid_argument("too many arguments");
        if (argc == 2) {
            size_t consumed;
            max_width = stoi(argv[1], &consumed);
            if (consumed != string(argv[1]).size()) throw invalid_argument("invalid width");
        }
        if (max_width < 0 || max_width > 8) throw invalid_argument("width must be 0 through 8");
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 2;
    }
    cout << "{\"status\":\"complete_in_declared_scope\",\"maximum_center_width\":" << max_width
         << ",\"maps\":48,\"initial_blocks\":1,\"target_blocks\":2,\"rows\":[";
    bool first_row = true;
    for (int width=0; width<=max_width; ++width) {
        for (int phase=0; phase<3; ++phase) {
            int count = 1;
            for (int i=0; i<width/2; ++i) count *= 11;
            if (width%2) count *= 6;
            vector<int> targets(count, -1);
            vector<pair<int,int>> edges;
            int surviving = 0;
            for (int code=0; code<count; ++code) {
                vector<int> value(48+width);
                for (int i=0; i<24; ++i) {
                    value[i] = min(patterns[phase][i], 5);
                    value[value.size()-1-i] = max(patterns[phase][i]-5, 0);
                }
                int remainder = code;
                for (int i=0; i<width/2; ++i) {
                    const int sum = remainder%11;
                    remainder /= 11;
                    value[24+i] = min(sum, 5);
                    value[24+width-1-i] = max(sum-5, 0);
                }
                if (width%2) value[24+width/2] = remainder;
                bool defined = true;
                for (int step=0; step<48; ++step) {
                    if (!plateau(value)) { defined=false; break; }
                }
                if (!defined) continue;
                ++surviving;
                bool matches = true;
                for (int i=0; i<48; ++i) {
                    if (value[i]+value[value.size()-1-i] != patterns[phase][i%24]) {
                        matches=false;
                        break;
                    }
                }
                if (!matches) continue;
                int target=0, place=1;
                for (int i=0; i<width/2; ++i) {
                    target += place*(value[48+i]+value[value.size()-1-48-i]);
                    place *= 11;
                }
                if (width%2) target += place*value[48+width/2];
                targets[code] = target;
                edges.emplace_back(code, target);
            }
            int cycles = 0;
            vector<int> colors(count, 0);
            for (int x=0; x<count; ++x) {
                if (colors[x] != 0) continue;
                int y=x;
                while (y>=0 && colors[y]==0) { colors[y]=x+1; y=targets[y]; }
                if (y>=0 && colors[y]==x+1) ++cycles;
                y=x;
                while (y>=0 && colors[y]==x+1) { colors[y]=-1; y=targets[y]; }
            }
            if (!first_row) cout << ',';
            first_row=false;
            cout << "{\"center_width\":" << width << ",\"phase\":" << phase
                 << ",\"centers\":" << count << ",\"survive48\":" << surviving
                 << ",\"growth_edges\":" << edges.size() << ",\"cycles\":" << cycles
                 << ",\"edges\":[";
            for (size_t i=0; i<edges.size(); ++i) {
                if (i) cout << ',';
                cout << '[' << edges[i].first << ',' << edges[i].second << ']';
            }
            cout << "]}";
        }
    }
    cout << "],\"larger_center_widths_excluded\":false,\"other_return_durations_excluded\":false}\n";
}
