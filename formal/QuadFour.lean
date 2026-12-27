import QuadThird

/-! Prefix implications. Rebuild with scripts/quad_sweeps.py. -/
namespace Quaternary
namespace Four
set_option maxRecDepth 8192
set_option maxHeartbeats 80000000

def p0 : Tree := .no
def p1 : Tree := .yes
def p2 := node 0 p0 p0 p0 p0 p0 p1 p1
def p3 := node 16 p0 p0 p0 p1 p0 p2 p1
def p4 := node 16 p0 p0 p0 p3 p0 p1 p1
def p5 := node 16 p0 p0 p0 p4 p0 p1 p1
def p6 := node 16 p0 p0 p0 p5 p0 p1 p1
def p7 := node 25 p0 p0 p0 p1 p1 p1 p1
def p8 := node 0 p1 p1 p0 p1 p0 p0 p0
def p9 := node 8 p0 p0 p1 p7 p1 p1 p8
def p10 := node 0 p0 p0 p0 p1 p0 p2 p9
def p11 := node 0 p0 p0 p0 p10 p0 p1 p1
def p12 := node 0 p0 p0 p0 p11 p0 p1 p1
def p13 := node 0 p0 p0 p0 p12 p0 p1 p1
def p14 := node 16 p0 p0 p0 p0 p1 p1 p1
def p15 := node 27 p1 p0 p1 p7 p1 p1 p1
def p16 := node 8 p0 p0 p1 p14 p15 p1 p8
def p17 := node 0 p0 p0 p0 p1 p0 p2 p16
def p18 := node 0 p0 p0 p0 p17 p0 p1 p1
def p19 := node 0 p0 p0 p0 p18 p0 p1 p1
def p20 := node 0 p0 p0 p0 p19 p0 p1 p1
def p21 := node 9 p0 p0 p0 p1 p1 p1 p1
def p22 := node 6 p1 p1 p1 p1 p0 p0 p0
def p23 := node 22 p1 p1 p1 p22 p1 p1 p1
def p24 := node 27 p1 p0 p0 p21 p23 p1 p1
def p25 := node 8 p0 p0 p1 p14 p24 p1 p8
def p26 := node 0 p0 p0 p0 p1 p0 p2 p25
def p27 := node 0 p0 p0 p0 p26 p0 p1 p1
def p28 := node 0 p0 p0 p0 p27 p0 p1 p1
def p29 := node 0 p0 p0 p0 p28 p0 p1 p1
def p30 := node 2 p1 p1 p0 p1 p0 p0 p0
def p31 := node 12 p0 p1 p1 p1 p1 p1 p0
def p32 := node 15 p1 p1 p1 p1 p1 p1 p31
def p33 := node 0 p1 p1 p0 p30 p1 p32 p1
def p34 := node 27 p1 p0 p0 p2 p33 p1 p1
def p35 := node 8 p0 p0 p1 p14 p34 p1 p8
def p36 := node 0 p0 p0 p0 p1 p0 p2 p35
def p37 := node 0 p0 p0 p0 p36 p0 p2 p1
def p38 := node 0 p0 p0 p0 p37 p0 p1 p1
def p39 := node 0 p0 p0 p0 p38 p0 p1 p1
def p40 := node 0 p0 p0 p0 p0 p1 p1 p1
def p41 := node 2 p1 p0 p0 p0 p0 p0 p0
def p42 := node 2 p1 p1 p0 p41 p0 p0 p0
def p43 := node 8 p0 p0 p0 p1 p1 p1 p0
def p44 := node 0 p0 p1 p1 p1 p0 p1 p43
def p45 := node 0 p1 p1 p0 p42 p0 p44 p1
def p46 := node 19 p1 p0 p0 p2 p45 p1 p1
def p47 := node 8 p0 p0 p1 p40 p46 p1 p8
def p48 := node 0 p0 p0 p0 p1 p0 p2 p47
def p49 := node 0 p0 p0 p0 p48 p0 p2 p9
def p50 := node 0 p0 p0 p0 p49 p0 p1 p1
def p51 := node 0 p0 p0 p0 p50 p0 p1 p1
def p52 := node 0 p0 p0 p0 p0 p0 p0 p1
def p53 := node 0 p1 p1 p0 p41 p0 p0 p0
def p54 := node 0 p0 p1 p1 p1 p0 p1 p0
def p55 := node 0 p1 p1 p0 p53 p0 p54 p1
def p56 := node 18 p1 p0 p0 p52 p55 p1 p1
def p57 := node 8 p0 p0 p1 p40 p56 p1 p8
def p58 := node 0 p0 p0 p0 p0 p0 p2 p57
def p59 := node 25 p0 p0 p0 p1 p1 p0 p1
def p60 := node 27 p1 p0 p1 p59 p1 p1 p1
def p61 := node 8 p0 p0 p1 p14 p60 p1 p8
def p62 := node 0 p0 p0 p0 p58 p0 p2 p61
def p63 := node 0 p0 p0 p0 p62 p0 p2 p1
def p64 := node 0 p0 p0 p0 p63 p0 p1 p1
def p65 := node 2 p1 p1 p0 p0 p0 p0 p0
def p66 := node 0 p1 p0 p0 p0 p0 p0 p0
def p67 := node 0 p1 p65 p0 p66 p0 p54 p1
def p68 := node 18 p1 p0 p0 p0 p67 p1 p1
def p69 := node 8 p0 p0 p1 p40 p68 p8 p0
def p70 := node 0 p0 p0 p0 p0 p0 p0 p69
def p71 := node 9 p0 p0 p0 p1 p1 p0 p1
def p72 := node 27 p1 p0 p0 p71 p23 p1 p1
def p73 := node 8 p0 p0 p1 p14 p72 p1 p0
def p74 := node 0 p0 p0 p0 p70 p0 p2 p73
def p75 := node 8 p0 p0 p1 p7 p1 p1 p0
def p76 := node 0 p0 p0 p0 p74 p0 p2 p75
def p77 := node 0 p0 p0 p0 p76 p0 p1 p1
def p78 := node 4 p0 p1 p1 p1 p0 p0 p0
def p79 := node 0 p0 p0 p0 p0 p78 p1 p1
def p80 := node 0 p1 p65 p0 p66 p0 p0 p1
def p81 := node 14 p1 p1 p1 p1 p1 p1 p0
def p82 := node 4 p0 p0 p1 p0 p0 p0 p0
def p83 := node 0 p0 p0 p0 p0 p80 p81 p82
def p84 := node 0 p0 p0 p0 p79 p83 p0 p0
def p85 := node 0 p0 p0 p0 p0 p0 p0 p84
def p86 := node 25 p1 p0 p0 p52 p33 p1 p1
def p87 := node 8 p0 p0 p1 p14 p86 p1 p0
def p88 := node 0 p0 p0 p0 p85 p0 p52 p87
def p89 := node 25 p1 p0 p1 p59 p1 p1 p1
def p90 := node 8 p0 p0 p1 p14 p89 p1 p0
def p91 := node 0 p0 p0 p0 p88 p0 p2 p90
def p92 := node 0 p0 p0 p0 p91 p0 p1 p1
def p93 := node 16 p0 p0 p0 p1 p0 p1 p1
def p94 := node 4 p0 p93 p1 p1 p0 p0 p0
def p95 := node 24 p0 p0 p0 p1 p1 p1 p1
def p96 := node 0 p94 p95 p1 p0 p0 p0 p0
def p97 := node 0 p0 p0 p0 p0 p78 p96 p1
def p98 := node 0 p1 p0 p0 p0 p0 p0 p1
def p99 := node 0 p0 p0 p0 p0 p98 p41 p0
def p100 := node 0 p0 p0 p0 p97 p99 p0 p0
def p101 := node 0 p0 p0 p0 p0 p0 p0 p100
def p102 := node 17 p1 p0 p0 p0 p45 p1 p1
def p103 := node 2 p1 p1 p1 p1 p0 p0 p0
def p104 := node 2 p1 p1 p0 p1 p0 p1 p103
def p105 := node 2 p1 p0 p0 p0 p1 p1 p1
def p106 := node 0 p0 p0 p0 p0 p1 p104 p105
def p107 := node 0 p0 p0 p1 p1 p1 p0 p0
def p108 := node 0 p1 p1 p0 p1 p0 p106 p107
def p109 := node 8 p0 p0 p0 p40 p102 p108 p0
def p110 := node 0 p0 p0 p0 p101 p0 p52 p109
def p111 := node 25 p1 p0 p0 p71 p23 p1 p1
def p112 := node 8 p0 p0 p1 p14 p111 p1 p0
def p113 := node 0 p0 p0 p0 p110 p0 p2 p112
def p114 := node 0 p0 p0 p0 p113 p0 p1 p1
def p115 := node 0 p0 p0 p0 p0 p0 p1 p0
def p116 := node 24 p0 p0 p0 p115 p1 p1 p1
def p117 := node 0 p0 p1 p116 p0 p0 p0 p0
def p118 := node 0 p94 p0 p0 p0 p0 p0 p0
def p119 := node 0 p0 p0 p0 p0 p117 p118 p1
def p120 := node 0 p0 p0 p0 p0 p66 p0 p0
def p121 := node 0 p0 p0 p0 p119 p120 p0 p0
def p122 := node 0 p0 p0 p0 p0 p0 p0 p121
def p123 := node 0 p1 p1 p0 p0 p0 p0 p0
def p124 := node 4 p1 p1 p1 p123 p0 p1 p1
def p125 := node 0 p1 p0 p0 p0 p55 p81 p124
def p126 := node 2 p1 p0 p0 p0 p0 p0 p30
def p127 := node 0 p0 p0 p0 p0 p1 p126 p0
def p128 := node 0 p1 p1 p0 p0 p0 p127 p107
def p129 := node 0 p0 p0 p0 p79 p125 p128 p0
def p130 := node 0 p0 p0 p0 p122 p0 p52 p129
def p131 := node 0 p0 p0 p0 p130 p0 p2 p87
def p132 := node 0 p0 p0 p0 p131 p0 p1 p1
def p133 := node 8 p0 p0 p0 p115 p1 p1 p0
def p134 := node 0 p0 p0 p133 p0 p0 p0 p0
def p135 := node 4 p0 p52 p1 p0 p0 p0 p0
def p136 := node 0 p135 p0 p0 p0 p0 p0 p0
def p137 := node 0 p0 p0 p0 p0 p134 p136 p1
def p138 := node 0 p0 p0 p0 p137 p0 p0 p0
def p139 := node 0 p0 p0 p0 p0 p0 p0 p138
def p140 := node 4 p1 p1 p1 p82 p0 p0 p0
def p141 := node 0 p0 p0 p0 p0 p78 p140 p1
def p142 := node 0 p1 p66 p0 p123 p0 p1 p1
def p143 := node 0 p1 p0 p0 p0 p67 p41 p142
def p144 := node 2 p1 p1 p1 p0 p0 p0 p0
def p145 := node 0 p0 p1 p0 p0 p0 p0 p0
def p146 := node 0 p0 p1 p144 p145 p0 p0 p0
def p147 := node 0 p1 p0 p0 p0 p0 p146 p1
def p148 := node 0 p0 p0 p0 p0 p147 p66 p0
def p149 := node 0 p0 p0 p1 p0 p0 p0 p0
def p150 := node 0 p1 p1 p0 p0 p0 p148 p149
def p151 := node 0 p0 p0 p0 p141 p143 p150 p0
def p152 := node 0 p0 p0 p0 p139 p0 p52 p151
def p153 := node 8 p0 p0 p1 p40 p102 p1 p0
def p154 := node 0 p0 p0 p0 p152 p0 p2 p153
def p155 := node 0 p0 p0 p0 p154 p0 p1 p1
def p156 := node 0 p0 p0 p0 p0 p1 p1 p0
def p157 := node 0 p0 p0 p156 p0 p0 p0 p0
def p158 := node 0 p0 p0 p0 p0 p157 p136 p0
def p159 := node 0 p0 p0 p0 p158 p0 p0 p0
def p160 := node 0 p0 p0 p0 p0 p0 p0 p159
def p161 := node 4 p0 p1 p1 p0 p0 p0 p0
def p162 := node 8 p0 p0 p1 p1 p1 p1 p0
def p163 := node 4 p1 p1 p162 p82 p0 p0 p0
def p164 := node 0 p0 p0 p0 p0 p161 p163 p1
def p165 := node 18 p1 p0 p0 p0 p0 p0 p43
def p166 := node 0 p0 p0 p0 p0 p165 p0 p0
def p167 := node 0 p0 p0 p0 p166 p0 p1 p0
def p168 := node 0 p167 p0 p0 p0 p0 p1 p1
def p169 := node 0 p1 p0 p0 p0 p80 p0 p168
def p170 := node 0 p0 p1 p149 p145 p0 p0 p0
def p171 := node 0 p1 p0 p0 p0 p0 p170 p1
def p172 := node 0 p0 p0 p0 p0 p171 p66 p0
def p173 := node 0 p0 p0 p52 p0 p0 p0 p0
def p174 := node 0 p1 p1 p0 p0 p0 p172 p173
def p175 := node 0 p0 p0 p0 p164 p169 p174 p0
def p176 := node 0 p0 p0 p0 p160 p0 p52 p175
def p177 := node 16 p1 p0 p0 p0 p55 p1 p1
def p178 := node 0 p0 p0 p0 p1 p1 p0 p1
def p179 := node 0 p1 p1 p1 p1 p1 p1 p178
def p180 := node 0 p1 p1 p0 p1 p0 p1 p179
def p181 := node 8 p0 p0 p1 p40 p177 p180 p0
def p182 := node 0 p0 p0 p0 p176 p0 p2 p181
def p183 := node 0 p0 p0 p0 p182 p0 p2 p1
def p184 := node 0 p82 p0 p0 p0 p0 p0 p0
def p185 := node 0 p0 p0 p0 p0 p157 p184 p0
def p186 := node 0 p0 p0 p0 p185 p0 p0 p0
def p187 := node 0 p0 p0 p0 p0 p0 p0 p186
def p188 := node 4 p0 p93 p1 p0 p0 p0 p0
def p189 := node 0 p188 p0 p156 p0 p0 p0 p0
def p190 := node 0 p0 p0 p0 p0 p161 p189 p1
def p191 := node 0 p1 p0 p0 p0 p98 p0 p168
def p192 := node 0 p1 p0 p0 p0 p0 p145 p1
def p193 := node 0 p0 p0 p0 p0 p192 p66 p0
def p194 := node 0 p1 p1 p0 p0 p0 p193 p173
def p195 := node 0 p0 p0 p0 p190 p191 p194 p0
def p196 := node 0 p0 p0 p0 p187 p0 p52 p195
def p197 := node 0 p1 p0 p0 p0 p67 p1 p1
def p198 := node 11 p1 p1 p0 p0 p1 p0 p0
def p199 := node 0 p198 p43 p0 p0 p0 p0 p0
def p200 := node 0 p1 p199 p0 p1 p0 p0 p0
def p201 := node 6 p1 p1 p1 p0 p0 p0 p0
def p202 := node 0 p0 p1 p1 p1 p0 p0 p0
def p203 := node 0 p0 p1 p201 p202 p0 p0 p0
def p204 := node 2 p1 p65 p0 p41 p0 p203 p1
def p205 := node 2 p93 p0 p0 p0 p0 p0 p0
def p206 := node 0 p1 p1 p0 p205 p0 p1 p103
def p207 := node 0 p0 p1 p149 p202 p0 p0 p0
def p208 := node 0 p0 p0 p0 p0 p207 p0 p0
def p209 := node 0 p0 p0 p1 p1 p0 p0 p0
def p210 := node 0 p0 p0 p208 p209 p0 p0 p0
def p211 := node 0 p210 p0 p0 p0 p1 p1 p0
def p212 := node 0 p0 p0 p0 p0 p204 p206 p211
def p213 := node 0 p0 p0 p0 p0 p1 p0 p0
def p214 := node 0 p0 p0 p0 p1 p213 p0 p0
def p215 := node 0 p0 p0 p0 p2 p115 p0 p0
def p216 := node 0 p1 p1 p1 p1 p214 p2 p215
def p217 := node 0 p1 p1 p0 p200 p0 p212 p216
def p218 := node 0 p0 p0 p1 p40 p197 p217 p0
def p219 := node 0 p0 p0 p0 p196 p0 p2 p218
def p220 := node 0 p0 p0 p0 p219 p0 p2 p9
def p221 := node 0 p0 p0 p213 p0 p0 p0 p0
def p222 := node 0 p0 p0 p0 p0 p221 p66 p0
def p223 := node 0 p0 p0 p0 p222 p0 p0 p0
def p224 := node 0 p0 p0 p0 p0 p0 p0 p223
def p225 := node 0 p0 p0 p0 p115 p1 p1 p0
def p226 := node 0 p0 p0 p225 p0 p0 p0 p0
def p227 := node 0 p1 p0 p156 p0 p0 p0 p0
def p228 := node 0 p0 p0 p0 p0 p226 p227 p1
def p229 := node 0 p115 p0 p0 p0 p0 p1 p1
def p230 := node 0 p1 p0 p0 p0 p66 p0 p229
def p231 := node 0 p0 p0 p0 p228 p230 p194 p0
def p232 := node 0 p0 p0 p0 p224 p0 p52 p231
def p233 := node 0 p0 p0 p66 p0 p0 p0 p0
def p234 := node 0 p0 p0 p0 p0 p0 p233 p1
def p235 := node 10 p1 p1 p1 p1 p1 p1 p0
def p236 := node 0 p0 p0 p0 p1 p1 p1 p1
def p237 := node 4 p0 p236 p1 p1 p0 p0 p0
def p238 := node 0 p1 p237 p0 p0 p0 p0 p0
def p239 := node 3 p1 p1 p0 p0 p0 p0 p0
def p240 := node 18 p1 p239 p0 p1 p0 p0 p1
def p241 := node 16 p0 p0 p0 p0 p0 p0 p1
def p242 := node 0 p0 p0 p0 p0 p240 p0 p241
def p243 := node 0 p1 p238 p0 p242 p1 p1 p1
def p244 := node 16 p1 p1 p115 p93 p0 p1 p1
def p245 := node 0 p0 p1 p156 p0 p0 p0 p0
def p246 := node 0 p0 p0 p0 p245 p1 p0 p0
def p247 := node 2 p1 p0 p246 p1 p0 p0 p0
def p248 := node 0 p247 p0 p0 p0 p0 p0 p0
def p249 := node 4 p243 p65 p244 p248 p0 p1 p1
def p250 := node 0 p1 p0 p0 p0 p80 p235 p249
def p251 := node 0 p66 p0 p0 p0 p0 p0 p0
def p252 := node 0 p1 p251 p0 p1 p0 p0 p0
def p253 := node 0 p1 p123 p0 p41 p0 p203 p1
def p254 := node 0 p1 p0 p0 p0 p0 p0 p30
def p255 := node 0 p210 p0 p0 p0 p0 p0 p0
def p256 := node 0 p0 p0 p0 p0 p253 p254 p255
def p257 := node 0 p1 p1 p1 p1 p0 p2 p215
def p258 := node 0 p1 p1 p0 p252 p0 p256 p257
def p259 := node 0 p0 p0 p1 p40 p250 p258 p0
def p260 := node 0 p0 p0 p0 p232 p0 p234 p259
def p261 := node 0 p0 p0 p0 p0 p213 p1 p1
def p262 := node 20 p0 p1 p1 p1 p1 p0 p1
def p263 := node 2 p1 p1 p0 p1 p261 p262 p235
def p264 := node 12 p1 p1 p1 p1 p1 p1 p263
def p265 := node 0 p1 p1 p0 p1 p1 p1 p264
def p266 := node 8 p0 p0 p1 p14 p60 p265 p123
def p267 := node 0 p0 p0 p0 p260 p0 p2 p266
def p268 := node 0 p0 p0 p0 p0 p82 p136 p1
def p269 := node 0 p1 p0 p0 p0 p0 p0 p229
def p270 := node 2 p1 p0 p0 p0 p0 p145 p1
def p271 := node 0 p0 p0 p0 p0 p270 p66 p0
def p272 := node 0 p1 p1 p0 p0 p0 p271 p173
def p273 := node 0 p0 p0 p0 p268 p269 p272 p0
def p274 := node 0 p0 p0 p0 p0 p0 p52 p273
def p275 := node 0 p0 p0 p0 p0 p240 p0 p0
def p276 := node 0 p1 p238 p0 p275 p1 p1 p0
def p277 := node 16 p1 p1 p0 p93 p0 p1 p1
def p278 := node 0 p0 p241 p156 p0 p0 p0 p0
def p279 := node 0 p0 p0 p0 p278 p1 p0 p0
def p280 := node 2 p1 p0 p279 p1 p0 p0 p0
def p281 := node 0 p280 p0 p0 p0 p0 p0 p0
def p282 := node 4 p276 p123 p277 p281 p0 p1 p1
def p283 := node 0 p1 p0 p0 p0 p98 p235 p282
def p284 := node 2 p1 p123 p0 p41 p0 p170 p1
def p285 := node 0 p0 p0 p0 p0 p284 p66 p0
def p286 := node 0 p1 p1 p0 p252 p0 p285 p257
def p287 := node 0 p0 p0 p1 p40 p283 p286 p0
def p288 := node 0 p0 p0 p0 p274 p0 p234 p287
def p289 := node 27 p1 p1 p52 p0 p1 p1 p1
def p290 := node 2 p289 p0 p0 p0 p0 p0 p0
def p291 := node 0 p290 p123 p0 p1 p0 p0 p0
def p292 := node 24 p0 p1 p1 p1 p1 p1 p1
def p293 := node 4 p120 p292 p1 p1 p0 p0 p0
def p294 := node 16 p292 p293 p0 p1 p0 p1 p1
def p295 := node 1 p1 p1 p0 p0 p0 p1 p1
def p296 := node 16 p295 p0 p0 p1 p78 p1 p1
def p297 := node 0 p0 p0 p149 p66 p0 p0 p1
def p298 := node 0 p0 p294 p296 p297 p1 p1 p1
def p299 := node 0 p298 p66 p0 p66 p1 p1 p1
def p300 := node 12 p1 p1 p1 p1 p1 p104 p299
def p301 := node 0 p0 p0 p0 p0 p213 p1 p0
def p302 := node 20 p0 p1 p1 p1 p0 p0 p1
def p303 := node 10 p1 p1 p0 p1 p1 p1 p0
def p304 := node 2 p1 p1 p0 p1 p301 p302 p303
def p305 := node 4 p1 p1 p1 p1 p1 p1 p304
def p306 := node 0 p1 p1 p0 p291 p145 p300 p305
def p307 := node 0 p0 p0 p1 p14 p72 p306 p123
def p308 := node 0 p0 p0 p0 p288 p0 p2 p307
def p309 := node 0 p0 p0 p0 p0 p157 p66 p1
def p310 := node 0 p0 p0 p0 p309 p269 p123 p0
def p311 := node 0 p0 p0 p0 p0 p0 p0 p310
def p312 := node 18 p1 p0 p0 p0 p0 p0 p1
def p313 := node 0 p0 p0 p0 p0 p312 p0 p0
def p314 := node 0 p0 p0 p0 p313 p1 p1 p0
def p315 := node 4 p314 p0 p277 p0 p0 p1 p1
def p316 := node 0 p1 p0 p0 p0 p66 p235 p315
def p317 := node 0 p1 p0 p0 p0 p0 p203 p1
def p318 := node 0 p0 p0 p0 p0 p317 p66 p0
def p319 := node 0 p0 p0 p0 p2 p0 p0 p0
def p320 := node 0 p1 p1 p1 p1 p0 p2 p319
def p321 := node 0 p1 p1 p0 p252 p0 p318 p320
def p322 := node 0 p0 p0 p1 p40 p316 p321 p0
def p323 := node 0 p0 p0 p0 p311 p0 p52 p322
def p324 := node 16 p0 p0 p0 p0 p78 p1 p1
def p325 := node 1 p0 p0 p1 p0 p0 p0 p0
def p326 := node 15 p1 p1 p1 p1 p1 p1 p0
def p327 := node 2 p1 p1 p325 p326 p0 p0 p0
def p328 := node 16 p1 p31 p1 p1 p0 p1 p1
def p329 := node 10 p1 p1 p1 p327 p328 p1 p0
def p330 := node 3 p1 p1 p0 p0 p0 p1 p1
def p331 := node 9 p1 p1 p0 p0 p1 p1 p1
def p332 := node 4 p331 p31 p1 p1 p1 p1 p1
def p333 := node 31 p1 p1 p1 p0 p1 p0 p1
def p334 := node 2 p1 p333 p2 p0 p0 p0 p0
def p335 := node 2 p1 p330 p332 p334 p0 p0 p0
def p336 := node 0 p335 p66 p0 p66 p0 p0 p0
def p337 := node 5 p1 p1 p1 p336 p1 p1 p1
def p338 := node 11 p1 p0 p0 p52 p33 p329 p337
def p339 := node 2 p1 p1 p0 p1 p0 p0 p30
def p340 := node 16 p1 p1 p0 p0 p0 p0 p1
def p341 := node 24 p0 p52 p340 p1 p1 p1 p1
def p342 := node 4 p120 p341 p1 p1 p0 p0 p0
def p343 := node 16 p292 p342 p0 p1 p0 p1 p1
def p344 := node 0 p0 p0 p149 p66 p0 p0 p0
def p345 := node 0 p0 p343 p296 p344 p1 p1 p1
def p346 := node 0 p345 p66 p0 p66 p0 p1 p1
def p347 := node 12 p1 p1 p1 p1 p1 p339 p346
def p348 := node 0 p1 p1 p0 p291 p145 p347 p305
def p349 := node 0 p0 p0 p1 p324 p338 p348 p0
def p350 := node 0 p0 p0 p0 p323 p0 p2 p349
def p351 := node 0 p0 p0 p0 p275 p0 p1 p0
def p352 := node 4 p351 p0 p277 p0 p0 p1 p1
def p353 := node 0 p1 p0 p0 p0 p0 p235 p352
def p354 := node 0 p0 p0 p0 p1 p0 p0 p0
def p355 := node 0 p1 p1 p0 p354 p0 p271 p149
def p356 := node 0 p0 p0 p0 p79 p353 p355 p0
def p357 := node 0 p0 p0 p0 p0 p0 p52 p356
def p358 := node 14 p1 p1 p1 p1 p1 p30 p0
def p359 := node 16 p0 p0 p0 p0 p0 p0 p358
def p360 := node 9 p1 p1 p1 p359 p1 p1 p1
def p361 := node 8 p0 p0 p0 p43 p1 p1 p0
def p362 := node 8 p241 p0 p0 p361 p1 p1 p0
def p363 := node 24 p360 p362 p0 p0 p22 p0 p1
def p364 := node 18 p1 p1 p0 p1 p1 p1 p1
def p365 := node 24 p0 p0 p52 p363 p364 p1 p1
def p366 := node 0 p0 p0 p1 p1 p1 p1 p0
def p367 := node 4 p0 p0 p361 p0 p0 p0 p0
def p368 := node 0 p0 p354 p366 p367 p0 p0 p0
def p369 := node 4 p94 p365 p1 p368 p0 p0 p0
def p370 := node 0 p0 p0 p0 p0 p78 p369 p1
def p371 := node 13 p0 p1 p1 p1 p1 p1 p0
def p372 := node 0 p0 p1 p325 p371 p0 p0 p0
def p373 := node 8 p1 p1 p1 p372 p328 p1 p0
def p374 := node 17 p0 p0 p0 p0 p1 p1 p1
def p375 := node 30 p1 p1 p1 p1 p1 p30 p374
def p376 := node 9 p1 p1 p0 p0 p1 p1 p375
def p377 := node 4 p376 p31 p1 p1 p1 p0 p1
def p378 := node 2 p1 p330 p377 p334 p0 p0 p0
def p379 := node 7 p1 p1 p1 p1 p0 p0 p0
def p380 := node 4 p0 p1 p1 p379 p0 p0 p0
def p381 := node 0 p380 p0 p0 p0 p0 p0 p0
def p382 := node 0 p378 p66 p0 p381 p0 p0 p0
def p383 := node 5 p1 p1 p1 p382 p1 p1 p1
def p384 := node 1 p1 p0 p0 p0 p45 p373 p383
def p385 := node 0 p0 p0 p0 p0 p202 p1 p0
def p386 := node 0 p0 p0 p149 p0 p0 p0 p0
def p387 := node 0 p0 p0 p385 p386 p0 p1 p1
def p388 := node 0 p387 p0 p0 p0 p0 p1 p1
def p389 := node 12 p0 p1 p1 p1 p1 p30 p388
def p390 := node 2 p1 p1 p0 p1 p115 p302 p303
def p391 := node 4 p1 p1 p1 p1 p1 p1 p390
def p392 := node 0 p1 p1 p0 p291 p0 p389 p391
def p393 := node 0 p0 p0 p1 p370 p384 p392 p0
def p394 := node 0 p0 p0 p0 p357 p0 p2 p393
def p395 := node 10 p1 p0 p0 p0 p1 p1 p0
def p396 := node 16 p0 p0 p0 p93 p0 p1 p1
def p397 := node 4 p115 p0 p396 p0 p0 p1 p1
def p398 := node 0 p1 p0 p0 p0 p0 p395 p397
def p399 := node 0 p0 p0 p0 p97 p398 p123 p0
def p400 := node 0 p0 p0 p0 p0 p0 p0 p399
def p401 := node 4 p1 p1 p1 p65 p0 p1 p0
def p402 := node 8 p0 p0 p0 p0 p1 p0 p0
def p403 := node 8 p0 p0 p0 p402 p1 p1 p0
def p404 := node 0 p403 p0 p0 p0 p0 p1 p1
def p405 := node 0 p404 p1 p0 p0 p0 p1 p1
def p406 := node 4 p1 p1 p1 p0 p0 p202 p405
def p407 := node 8 p0 p0 p1 p401 p1 p1 p406
def p408 := node 4 p0 p52 p1 p1 p0 p0 p0
def p409 := node 0 p0 p0 p0 p408 p0 p0 p1
def p410 := node 0 p0 p1 p409 p1 p0 p0 p0
def p411 := node 0 p0 p1 p407 p410 p0 p0 p0
def p412 := node 6 p1 p1 p1 p1 p1 p0 p0
def p413 := node 16 p0 p0 p0 p0 p0 p0 p412
def p414 := node 9 p1 p1 p1 p413 p1 p1 p1
def p415 := node 24 p414 p362 p0 p0 p22 p0 p1
def p416 := node 24 p0 p0 p52 p415 p364 p1 p1
def p417 := node 0 p0 p0 p0 p1 p1 p1 p0
def p418 := node 10 p1 p0 p0 p0 p1 p30 p0
def p419 := node 8 p0 p0 p0 p417 p1 p418 p0
def p420 := node 0 p0 p0 p419 p0 p0 p0 p0
def p421 := node 0 p0 p354 p366 p420 p0 p0 p0
def p422 := node 4 p94 p416 p1 p421 p0 p0 p0
def p423 := node 0 p0 p0 p0 p0 p411 p422 p1
def p424 := node 20 p0 p1 p1 p0 p0 p0 p1
def p425 := node 0 p0 p424 p115 p0 p0 p0 p0
def p426 := node 0 p0 p0 p209 p425 p0 p0 p0
def p427 := node 0 p426 p0 p0 p0 p0 p0 p0
def p428 := node 5 p1 p1 p1 p427 p0 p1 p1
def p429 := node 0 p1 p0 p0 p0 p55 p373 p428
def p430 := node 0 p0 p0 p0 p0 p78 p1 p0
def p431 := node 0 p0 p0 p430 p344 p0 p1 p1
def p432 := node 0 p431 p0 p0 p0 p0 p1 p1
def p433 := node 0 p0 p0 p0 p0 p1 p30 p432
def p434 := node 2 p1 p0 p0 p2 p115 p0 p8
def p435 := node 0 p1 p1 p1 p1 p1 p1 p434
def p436 := node 0 p1 p1 p0 p291 p0 p433 p435
def p437 := node 0 p0 p0 p1 p423 p429 p436 p0
def p438 := node 0 p0 p0 p0 p400 p0 p2 p437
def p439 := node 0 p1 p1 p65 p0 p0 p0 p0
def p440 := node 0 p0 p0 p0 p0 p117 p439 p1
def p441 := node 0 p0 p0 p0 p0 p0 p41 p0
def p442 := node 0 p0 p0 p0 p440 p441 p0 p0
def p443 := node 0 p0 p0 p0 p0 p0 p0 p442
def p444 := node 8 p0 p0 p0 p0 p1 p1 p0
def p445 := node 0 p444 p0 p0 p0 p0 p1 p1
def p446 := node 0 p445 p1 p0 p0 p0 p1 p1
def p447 := node 4 p1 p1 p1 p0 p0 p202 p446
def p448 := node 8 p0 p0 p1 p401 p1 p1 p447
def p449 := node 7 p1 p1 p1 p0 p0 p0 p0
def p450 := node 2 p1 p449 p0 p0 p0 p0 p0
def p451 := node 0 p0 p52 p1 p450 p0 p0 p0
def p452 := node 0 p0 p0 p0 p451 p0 p0 p1
def p453 := node 0 p0 p1 p452 p1 p0 p0 p0
def p454 := node 0 p0 p1 p448 p453 p0 p0 p0
def p455 := node 9 p0 p0 p0 p1 p1 p1 p0
def p456 := node 0 p0 p1 p145 p145 p0 p0 p0
def p457 := node 16 p0 p0 p0 p0 p456 p1 p1
def p458 := node 0 p0 p0 p0 p455 p457 p0 p0
def p459 := node 7 p1 p1 p1 p1 p458 p1 p1
def p460 := node 18 p1 p1 p0 p0 p0 p1 p1
def p461 := node 2 p1 p1 p460 p0 p0 p0 p0
def p462 := node 4 p0 p2 p459 p461 p0 p0 p0
def p463 := node 0 p1 p1 p1 p0 p0 p0 p1
def p464 := node 0 p52 p0 p0 p0 p0 p0 p0
def p465 := node 24 p463 p464 p0 p0 p22 p0 p1
def p466 := node 24 p0 p0 p0 p465 p364 p1 p1
def p467 := node 4 p462 p466 p1 p157 p0 p0 p0
def p468 := node 0 p0 p0 p0 p0 p454 p467 p1
def p469 := node 0 p0 p424 p2 p0 p0 p0 p0
def p470 := node 0 p0 p0 p107 p469 p0 p0 p0
def p471 := node 0 p470 p0 p0 p0 p0 p0 p0
def p472 := node 4 p1 p1 p1 p471 p0 p1 p1
def p473 := node 0 p1 p0 p0 p0 p67 p373 p472
def p474 := node 16 p0 p1 p52 p0 p0 p0 p1
def p475 := node 0 p474 p0 p0 p0 p0 p0 p0
def p476 := node 0 p475 p66 p0 p1 p0 p0 p0
def p477 := node 0 p2 p0 p0 p0 p0 p1 p1
def p478 := node 0 p0 p0 p0 p0 p1 p41 p477
def p479 := node 0 p0 p0 p1 p0 p1 p0 p0
def p480 := node 0 p1 p1 p0 p476 p0 p478 p479
def p481 := node 0 p0 p0 p1 p468 p473 p480 p0
def p482 := node 0 p0 p0 p0 p443 p0 p52 p481
def p483 := node 4 p0 p0 p1 p65 p0 p0 p0
def p484 := node 0 p1 p1 p1 p0 p0 p0 p0
def p485 := node 0 p0 p313 p0 p0 p0 p0 p0
def p486 := node 2 p484 p485 p0 p0 p1 p0 p0
def p487 := node 18 p1 p486 p0 p66 p0 p1 p1
def p488 := node 4 p1 p1 p1 p0 p0 p145 p2
def p489 := node 0 p0 p0 p0 p483 p487 p66 p488
def p490 := node 0 p0 p1 p489 p0 p0 p0 p0
def p491 := node 16 p0 p0 p0 p0 p145 p1 p1
def p492 := node 0 p0 p0 p0 p455 p491 p0 p0
def p493 := node 7 p1 p1 p1 p1 p492 p1 p1
def p494 := node 0 p1 p0 p0 p0 p0 p1 p1
def p495 := node 2 p1 p1 p494 p0 p0 p0 p0
def p496 := node 4 p0 p2 p493 p495 p0 p0 p0
def p497 := node 4 p496 p466 p1 p157 p0 p0 p0
def p498 := node 0 p0 p0 p0 p0 p490 p497 p1
def p499 := node 0 p0 p0 p0 p65 p0 p0 p0
def p500 := node 0 p0 p499 p149 p82 p0 p0 p0
def p501 := node 16 p1 p161 p1 p1 p0 p1 p1
def p502 := node 8 p1 p1 p1 p500 p501 p1 p0
def p503 := node 4 p1 p1 p1 p0 p0 p1 p1
def p504 := node 0 p1 p0 p0 p0 p80 p502 p503
def p505 := node 0 p0 p93 p0 p0 p0 p0 p0
def p506 := node 0 p0 p1 p144 p505 p0 p0 p0
def p507 := node 2 p1 p0 p0 p0 p0 p506 p1
def p508 := node 0 p0 p0 p0 p0 p507 p66 p0
def p509 := node 0 p1 p1 p0 p0 p0 p508 p479
def p510 := node 0 p0 p0 p0 p498 p504 p509 p0
def p511 := node 0 p0 p0 p0 p0 p0 p52 p510
def p512 := node 2 p484 p0 p0 p0 p0 p0 p0
def p513 := node 18 p1 p512 p0 p66 p0 p1 p1
def p514 := node 0 p0 p0 p0 p483 p513 p66 p488
def p515 := node 0 p0 p1 p514 p0 p0 p0 p0
def p516 := node 0 p1 p1 p0 p0 p0 p52 p66
def p517 := node 0 p516 p0 p0 p0 p0 p0 p1
def p518 := node 0 p0 p2 p517 p0 p0 p0 p0
def p519 := node 0 p1 p1 p0 p0 p0 p0 p52
def p520 := node 16 p0 p0 p0 p241 p519 p1 p1
def p521 := node 4 p518 p520 p1 p0 p0 p0 p0
def p522 := node 0 p0 p0 p0 p0 p515 p521 p1
def p523 := node 0 p1 p0 p0 p0 p0 p0 p156
def p524 := node 16 p0 p0 p0 p0 p0 p1 p1
def p525 := node 0 p0 p0 p0 p524 p1 p0 p0
def p526 := node 0 p1 p0 p0 p0 p0 p0 p525
def p527 := node 0 p0 p0 p0 p0 p526 p0 p0
def p528 := node 0 p0 p0 p0 p527 p0 p1 p0
def p529 := node 0 p528 p0 p0 p0 p0 p1 p1
def p530 := node 0 p1 p0 p0 p0 p523 p66 p529
def p531 := node 0 p0 p0 p0 p522 p530 p123 p0
def p532 := node 0 p0 p0 p0 p0 p0 p0 p531

theorem c22 : check 5 G p1 p1 p6=true :=
  by decide +kernel
theorem c21 : check 6 G p1 p6 p13=true :=
  by decide +kernel
theorem c20 : check 7 G p1 p13 p20=true :=
  by decide +kernel
theorem c19 : check 8 G p1 p20 p29=true :=
  by decide +kernel
theorem c18 : check 9 G p1 p29 p39=true :=
  by decide +kernel
theorem c17 : check 9 G p1 p39 p51=true :=
  by decide +kernel
theorem c16 : check 9 G (guard 4) p51 p64=true :=
  by decide +kernel
theorem c15 : check 9 G (guard 4) p64 p77=true :=
  by decide +kernel
theorem c14 : check 8 G (guard 4) p77 p92=true :=
  by decide +kernel
theorem c13 : check 9 G (guard 4) p92 p114=true :=
  by decide +kernel
theorem c12 : check 9 G (guard 4) p114 p132=true :=
  by decide +kernel
theorem c11 : check 9 G (guard 4) p132 p155=true :=
  by decide +kernel
theorem c10 : check 10 G (guard 4) p155 p183=true :=
  by decide +kernel
theorem c9 : check 10 G (guard 4) p183 p220=true :=
  by decide +kernel
theorem c8 : check 10 G (guard 4) p220 p267=true :=
  by decide +kernel
theorem c7 : check 10 G (guard 3) p267 p308=true :=
  by decide +kernel
theorem c6 : check 10 G (guard 3) p308 p350=true :=
  by decide +kernel
theorem c5 : check 10 G (guard 2) p350 p394=true :=
  by decide +kernel
theorem c4 : check 10 G (guard 2) p394 p438=true :=
  by decide +kernel
theorem c3 : check 10 G (guard 2) p438 p482=true :=
  by decide +kernel
theorem c2 : check 10 G (guard 1) p482 p511=true :=
  by decide +kernel
theorem c1 : check 10 G (guard 1) p511 p532=true :=
  by decide +kernel
theorem c0 : check 9 G (guard 1) p532 p0=true :=
  by decide +kernel

end Four
open Four in
theorem fourBySixteen : Bound 4 16 := by
  intro w h
  apply Classical.byContradiction
  intro e
  have r22 := sound c22 (h 22) (always _) (always _)
  have r21 := sound c21 (h 21) (always _) r22
  have r20 := sound c20 (h 20) (always _) r21
  have r19 := sound c19 (h 19) (always _) r20
  have r18 := sound c18 (h 18) (always _) r19
  have r17 := sound c17 (h 17) (always _) r18
  have r16 := sound c16 (h 16) (block 0 4 noneYet h e 16 (by decide)) r17
  have r15 := sound c15 (h 15) (block 0 4 noneYet h e 15 (by decide)) r16
  have r14 := sound c14 (h 14) (block 0 4 noneYet h e 14 (by decide)) r15
  have r13 := sound c13 (h 13) (block 0 4 noneYet h e 13 (by decide)) r14
  have r12 := sound c12 (h 12) (block 0 4 noneYet h e 12 (by decide)) r13
  have r11 := sound c11 (h 11) (block 0 4 noneYet h e 11 (by decide)) r12
  have r10 := sound c10 (h 10) (block 0 4 noneYet h e 10 (by decide)) r11
  have r9 := sound c9 (h 9) (block 0 4 noneYet h e 9 (by decide)) r10
  have r8 := sound c8 (h 8) (block 0 4 noneYet h e 8 (by decide)) r9
  have r7 := sound c7 (h 7) (block 1 3 firstBound h e 7 (by decide)) r8
  have r6 := sound c6 (h 6) (block 1 3 firstBound h e 6 (by decide)) r7
  have r5 := sound c5 (h 5) (block 2 2 twoByEleven h e 5 (by decide)) r6
  have r4 := sound c4 (h 4) (block 2 2 twoByEleven h e 4 (by decide)) r5
  have r3 := sound c3 (h 3) (block 2 2 twoByEleven h e 3 (by decide)) r4
  have r2 := sound c2 (h 2) (block 3 1 threeByFourteen h e 2 (by decide)) r3
  have r1 := sound c1 (h 1) (block 3 1 threeByFourteen h e 1 (by decide)) r2
  have r0 := sound c0 (h 0) (block 3 1 threeByFourteen h e 0 (by decide)) r1
  exact never _ r0

#print axioms fourBySixteen
end Quaternary
