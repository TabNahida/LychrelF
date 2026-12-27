import QuadPeel

/-! Prefix implications. Rebuild with scripts/quad_layers.py. -/
namespace Quaternary
namespace Second
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

def p0 : Tree := .no
def p1 : Tree := .yes
def p2 := node 31 p1 p0 p1 p1 p1 p1 p1
def p3 := node 31 p1 p1 p1 p1 p0 p2 p1
def p4 := node 31 p1 p1 p1 p3 p1 p1 p1
def p5 := node 31 p0 p0 p0 p1 p1 p1 p1
def p6 := node 31 p1 p1 p0 p1 p1 p1 p1
def p7 := node 31 p1 p1 p1 p5 p1 p1 p6
def p8 := node 31 p1 p1 p1 p1 p0 p2 p7
def p9 := node 31 p1 p1 p1 p8 p1 p1 p1
def p10 := node 31 p0 p0 p0 p0 p1 p1 p1
def p11 := node 31 p1 p0 p0 p1 p1 p1 p1
def p12 := node 31 p1 p0 p1 p11 p1 p1 p1
def p13 := node 31 p1 p1 p1 p10 p12 p1 p6
def p14 := node 31 p1 p1 p1 p0 p0 p2 p13
def p15 := node 31 p1 p1 p1 p14 p1 p1 p1
def p16 := node 31 p1 p1 p2 p1 p0 p0 p1
def p17 := node 31 p1 p1 p1 p16 p1 p1 p1
def p18 := node 31 p1 p0 p0 p11 p17 p1 p1
def p19 := node 31 p1 p1 p1 p1 p1 p1 p0
def p20 := node 31 p1 p1 p1 p10 p18 p19 p0
def p21 := node 31 p1 p1 p1 p0 p0 p0 p20
def p22 := node 31 p1 p1 p1 p21 p0 p1 p1
def p23 := node 31 p1 p1 p1 p0 p1 p1 p1
def p24 := node 31 p1 p1 p1 p1 p1 p0 p1
def p25 := node 31 p1 p1 p0 p24 p0 p0 p1
def p26 := node 31 p1 p23 p0 p25 p1 p1 p1
def p27 := node 31 p1 p1 p0 p26 p0 p0 p1
def p28 := node 31 p0 p0 p1 p1 p1 p1 p1
def p29 := node 31 p1 p1 p1 p28 p1 p1 p0
def p30 := node 31 p1 p1 p1 p1 p1 p1 p29
def p31 := node 31 p1 p1 p1 p27 p1 p30 p1
def p32 := node 31 p1 p0 p0 p11 p31 p1 p1
def p33 := node 31 p1 p1 p1 p10 p32 p0 p0
def p34 := node 31 p1 p1 p1 p0 p0 p0 p33
def p35 := node 31 p0 p1 p1 p1 p1 p1 p1
def p36 := node 31 p1 p1 p1 p35 p1 p1 p0
def p37 := node 31 p1 p1 p1 p34 p0 p2 p36
def p38 := node 31 p1 p0 p0 p0 p1 p1 p1
def p39 := node 31 p28 p1 p1 p1 p1 p1 p1
def p40 := node 31 p39 p1 p1 p1 p1 p1 p1
def p41 := node 31 p1 p0 p0 p0 p0 p0 p1
def p42 := node 31 p1 p40 p0 p41 p0 p0 p1
def p43 := node 31 p0 p0 p0 p19 p23 p1 p1
def p44 := node 31 p1 p1 p0 p43 p1 p0 p0
def p45 := node 31 p1 p1 p1 p1 p1 p1 p44
def p46 := node 31 p1 p1 p1 p42 p1 p45 p1
def p47 := node 31 p1 p0 p0 p38 p46 p19 p0
def p48 := node 31 p1 p1 p1 p10 p47 p0 p0
def p49 := node 31 p1 p1 p1 p0 p0 p0 p48
def p50 := node 31 p0 p0 p1 p1 p0 p1 p1
def p51 := node 31 p1 p0 p0 p0 p0 p1 p1
def p52 := node 31 p1 p50 p51 p1 p1 p1 p1
def p53 := node 31 p1 p52 p1 p1 p1 p1 p1
def p54 := node 31 p1 p1 p1 p53 p1 p1 p1
def p55 := node 31 p1 p1 p1 p1 p1 p1 p19
def p56 := node 31 p1 p1 p1 p28 p54 p55 p0
def p57 := node 31 p1 p1 p1 p49 p0 p2 p56
def p58 := node 31 p0 p0 p0 p0 p24 p1 p1
def p59 := node 31 p0 p0 p0 p0 p0 p1 p1
def p60 := node 31 p1 p1 p1 p1 p1 p0 p0
def p61 := node 31 p59 p1 p1 p60 p1 p1 p1
def p62 := node 31 p1 p1 p1 p1 p0 p0 p1
def p63 := node 31 p61 p62 p0 p0 p1 p1 p1
def p64 := node 31 p1 p63 p0 p41 p0 p0 p1
def p65 := node 31 p1 p1 p1 p1 p0 p1 p1
def p66 := node 31 p1 p1 p1 p1 p1 p65 p0
def p67 := node 31 p1 p1 p0 p64 p1 p66 p1
def p68 := node 31 p1 p0 p0 p38 p67 p19 p0
def p69 := node 31 p1 p1 p1 p58 p68 p0 p0
def p70 := node 31 p1 p1 p1 p0 p0 p0 p69
def p71 := node 31 p0 p0 p0 p51 p1 p1 p1
def p72 := node 31 p1 p1 p0 p0 p1 p1 p1
def p73 := node 31 p1 p72 p1 p1 p1 p1 p1
def p74 := node 31 p1 p1 p1 p1 p73 p0 p0
def p75 := node 31 p1 p1 p1 p1 p74 p1 p1
def p76 := node 31 p1 p1 p1 p75 p1 p1 p1
def p77 := node 31 p1 p1 p1 p2 p76 p1 p1
def p78 := node 31 p1 p1 p1 p1 p0 p0 p0
def p79 := node 31 p1 p1 p1 p1 p1 p1 p78
def p80 := node 31 p1 p1 p1 p1 p1 p1 p79
def p81 := node 31 p1 p1 p1 p1 p1 p1 p80
def p82 := node 31 p1 p1 p0 p35 p1 p1 p1
def p83 := node 31 p0 p0 p0 p10 p1 p1 p1
def p84 := node 31 p1 p1 p0 p83 p1 p1 p1
def p85 := node 31 p1 p0 p0 p84 p1 p1 p1
def p86 := node 31 p0 p0 p82 p85 p1 p1 p1
def p87 := node 31 p1 p1 p1 p1 p1 p81 p86
def p88 := node 31 p1 p1 p0 p0 p0 p87 p19
def p89 := node 31 p1 p1 p1 p71 p77 p88 p0
def p90 := node 31 p1 p1 p1 p70 p0 p2 p89
def p91 := node 31 p0 p35 p1 p1 p1 p1 p1
def p92 := node 31 p91 p6 p1 p6 p1 p1 p1
def p93 := node 31 p0 p0 p0 p0 p1 p92 p1
def p94 := node 31 p1 p1 p1 p23 p1 p1 p1
def p95 := node 31 p35 p1 p1 p1 p1 p1 p1
def p96 := node 31 p1 p1 p1 p0 p0 p0 p1
def p97 := node 31 p1 p94 p95 p96 p0 p1 p1
def p98 := node 31 p1 p1 p1 p1 p1 p97 p0
def p99 := node 31 p1 p1 p0 p41 p65 p98 p1
def p100 := node 31 p1 p0 p0 p38 p99 p19 p0
def p101 := node 31 p1 p1 p1 p93 p100 p0 p0
def p102 := node 31 p1 p1 p1 p0 p0 p0 p101
def p103 := node 31 p0 p0 p0 p0 p60 p1 p1
def p104 := node 31 p1 p1 p62 p1 p1 p1 p1
def p105 := node 31 p1 p1 p1 p104 p0 p0 p0
def p106 := node 31 p1 p1 p1 p1 p1 p1 p105
def p107 := node 31 p1 p1 p1 p1 p1 p1 p106
def p108 := node 31 p1 p1 p1 p65 p1 p107 p1
def p109 := node 31 p1 p1 p0 p19 p0 p1 p1
def p110 := node 31 p1 p1 p1 p109 p0 p1 p0
def p111 := node 31 p1 p23 p0 p0 p0 p1 p1
def p112 := node 31 p1 p1 p1 p0 p1 p65 p0
def p113 := node 31 p1 p112 p0 p0 p1 p0 p1
def p114 := node 31 p1 p1 p1 p0 p1 p0 p1
def p115 := node 31 p1 p114 p0 p0 p0 p1 p1
def p116 := node 31 p1 p0 p1 p0 p1 p1 p1
def p117 := node 31 p65 p115 p1 p116 p1 p1 p1
def p118 := node 31 p111 p113 p1 p117 p1 p1 p1
def p119 := node 31 p1 p1 p1 p118 p1 p1 p1
def p120 := node 31 p1 p0 p39 p11 p108 p110 p119
def p121 := node 31 p1 p1 p1 p62 p1 p1 p1
def p122 := node 31 p1 p1 p1 p1 p121 p24 p0
def p123 := node 31 p1 p1 p1 p1 p1 p1 p122
def p124 := node 31 p1 p1 p1 p1 p1 p1 p123
def p125 := node 31 p0 p0 p0 p83 p1 p1 p1
def p126 := node 31 p0 p0 p0 p125 p1 p1 p1
def p127 := node 31 p0 p0 p82 p126 p1 p1 p1
def p128 := node 31 p1 p1 p1 p1 p1 p124 p127
def p129 := node 31 p1 p1 p0 p0 p0 p128 p19
def p130 := node 31 p1 p1 p1 p103 p120 p129 p0
def p131 := node 31 p1 p1 p1 p102 p0 p2 p130
def p132 := node 31 p1 p1 p94 p35 p1 p0 p0
def p133 := node 31 p0 p0 p0 p0 p132 p1 p1
def p134 := node 31 p1 p23 p0 p41 p65 p78 p1
def p135 := node 31 p1 p0 p0 p59 p134 p19 p0
def p136 := node 31 p1 p1 p1 p133 p135 p0 p0
def p137 := node 31 p1 p1 p1 p0 p0 p0 p136
def p138 := node 31 p1 p1 p1 p1 p1 p41 p1
def p139 := node 31 p0 p0 p0 p82 p1 p1 p1
def p140 := node 31 p1 p1 p0 p0 p0 p0 p0
def p141 := node 31 p1 p5 p1 p1 p140 p0 p1
def p142 := node 31 p23 p139 p141 p140 p19 p0 p1
def p143 := node 31 p1 p138 p10 p142 p6 p1 p1
def p144 := node 31 p1 p1 p59 p1 p1 p1 p1
def p145 := node 31 p1 p0 p0 p1 p0 p0 p1
def p146 := node 31 p1 p1 p1 p0 p1 p0 p0
def p147 := node 31 p1 p146 p0 p1 p1 p62 p1
def p148 := node 31 p1 p1 p0 p59 p0 p0 p0
def p149 := node 31 p1 p1 p1 p35 p1 p147 p148
def p150 := node 31 p1 p145 p149 p1 p1 p1 p1
def p151 := node 31 p0 p144 p55 p150 p1 p1 p1
def p152 := node 31 p91 p143 p1 p151 p1 p1 p1
def p153 := node 31 p0 p0 p0 p0 p60 p152 p1
def p154 := node 31 p1 p0 p0 p11 p0 p1 p1
def p155 := node 31 p1 p1 p1 p0 p0 p0 p0
def p156 := node 31 p1 p1 p1 p155 p0 p0 p0
def p157 := node 31 p156 p0 p0 p0 p0 p0 p1
def p158 := node 31 p1 p23 p0 p157 p0 p0 p1
def p159 := node 31 p1 p1 p154 p158 p0 p0 p1
def p160 := node 31 p1 p1 p1 p159 p1 p55 p1
def p161 := node 31 p1 p1 p1 p0 p0 p1 p0
def p162 := node 31 p1 p146 p0 p0 p0 p0 p1
def p163 := node 31 p94 p0 p1 p1 p0 p1 p1
def p164 := node 31 p163 p51 p1 p0 p1 p1 p1
def p165 := node 31 p51 p162 p1 p164 p1 p1 p1
def p166 := node 31 p1 p1 p1 p165 p1 p1 p1
def p167 := node 31 p1 p0 p0 p11 p160 p161 p166
def p168 := node 31 p1 p1 p1 p24 p1 p1 p1
def p169 := node 31 p1 p1 p1 p1 p65 p0 p0
def p170 := node 31 p1 p1 p1 p1 p1 p169 p1
def p171 := node 31 p1 p1 p0 p41 p0 p0 p1
def p172 := node 31 p1 p1 p1 p1 p121 p171 p0
def p173 := node 31 p1 p1 p1 p1 p168 p170 p172
def p174 := node 31 p1 p1 p1 p1 p1 p1 p173
def p175 := node 31 p0 p0 p82 p10 p1 p1 p1
def p176 := node 31 p1 p1 p1 p1 p1 p174 p175
def p177 := node 31 p1 p1 p0 p0 p0 p176 p19
def p178 := node 31 p1 p1 p1 p153 p167 p177 p0
def p179 := node 31 p1 p1 p1 p137 p0 p2 p178
def p180 := node 31 p0 p1 p0 p0 p1 p1 p1
def p181 := node 31 p0 p180 p1 p1 p1 p1 p1
def p182 := node 31 p181 p6 p1 p0 p1 p1 p1
def p183 := node 31 p0 p0 p0 p0 p19 p182 p1
def p184 := node 31 p1 p1 p1 p0 p0 p1 p1
def p185 := node 27 p1 p0 p0 p0 p0 p0 p1
def p186 := node 31 p1 p1 p23 p0 p0 p0 p0
def p187 := node 31 p1 p184 p0 p185 p0 p186 p1
def p188 := node 31 p1 p0 p0 p59 p187 p19 p0
def p189 := node 31 p1 p1 p1 p183 p188 p0 p0
def p190 := node 31 p1 p1 p1 p0 p0 p0 p189
def p191 := node 31 p1 p1 p1 p155 p1 p1 p1
def p192 := node 31 p1 p1 p1 p191 p1 p1 p1
def p193 := node 31 p0 p0 p1 p0 p1 p1 p1
def p194 := node 31 p10 p1 p19 p193 p1 p1 p1
def p195 := node 31 p1 p1 p1 p59 p161 p60 p194
def p196 := node 31 p1 p1 p1 p192 p1 p1 p195
def p197 := node 31 p1 p155 p0 p0 p0 p0 p1
def p198 := node 31 p1 p59 p1 p197 p0 p0 p1
def p199 := node 31 p1 p0 p35 p198 p0 p140 p1
def p200 := node 31 p0 p1 p199 p1 p1 p1 p1
def p201 := node 31 p1 p1 p196 p200 p0 p0 p0
def p202 := node 31 p23 p139 p0 p0 p0 p0 p1
def p203 := node 31 p1 p0 p10 p202 p0 p1 p1
def p204 := node 23 p1 p0 p0 p0 p0 p0 p1
def p205 := node 31 p1 p146 p0 p1 p204 p0 p1
def p206 := node 31 p1 p1 p1 p35 p1 p205 p0
def p207 := node 31 p1 p0 p206 p1 p1 p1 p1
def p208 := node 31 p0 p6 p19 p207 p1 p1 p1
def p209 := node 31 p91 p203 p1 p208 p1 p1 p1
def p210 := node 31 p0 p0 p0 p0 p201 p209 p1
def p211 := node 31 p155 p0 p0 p0 p0 p0 p1
def p212 := node 31 p1 p1 p23 p59 p211 p0 p0
def p213 := node 31 p1 p1 p1 p1 p1 p1 p212
def p214 := node 31 p1 p1 p1 p171 p1 p213 p1
def p215 := node 31 p1 p1 p0 p0 p0 p0 p1
def p216 := node 31 p1 p1 p1 p155 p1 p215 p0
def p217 := node 31 p1 p1 p1 p216 p1 p1 p1
def p218 := node 31 p217 p0 p0 p0 p0 p1 p1
def p219 := node 29 p0 p0 p0 p0 p0 p1 p1
def p220 := node 31 p1 p1 p1 p155 p219 p185 p0
def p221 := node 31 p220 p0 p0 p0 p0 p1 p1
def p222 := node 31 p221 p51 p1 p0 p1 p1 p1
def p223 := node 31 p218 p162 p1 p222 p1 p1 p1
def p224 := node 31 p1 p1 p1 p223 p1 p1 p1
def p225 := node 31 p1 p0 p0 p11 p214 p161 p224
def p226 := node 31 p1 p1 p1 p65 p0 p0 p1
def p227 := node 31 p1 p1 p1 p19 p0 p1 p1
def p228 := node 31 p1 p1 p1 p227 p0 p0 p0
def p229 := node 31 p1 p1 p1 p1 p121 p226 p228
def p230 := node 31 p1 p1 p1 p1 p1 p1 p229
def p231 := node 31 p1 p1 p1 p1 p1 p230 p83
def p232 := node 31 p1 p1 p0 p0 p0 p231 p19
def p233 := node 31 p1 p1 p1 p210 p225 p232 p0
def p234 := node 31 p1 p1 p1 p190 p0 p2 p233
def p235 := node 31 p1 p1 p1 p0 p51 p0 p0
def p236 := node 31 p1 p1 p1 p235 p1 p1 p1
def p237 := node 31 p1 p1 p236 p0 p0 p1 p0
def p238 := node 31 p1 p1 p19 p0 p1 p1 p1
def p239 := node 31 p1 p1 p0 p0 p237 p238 p1
def p240 := node 30 p1 p1 p23 p0 p0 p0 p0
def p241 := node 31 p1 p1 p0 p41 p0 p240 p23
def p242 := node 31 p1 p1 p0 p41 p241 p19 p0
def p243 := node 31 p1 p1 p0 p239 p242 p0 p1
def p244 := node 31 p1 p1 p1 p0 p0 p0 p243
def p245 := node 27 p0 p0 p0 p0 p0 p1 p1
def p246 := node 31 p245 p0 p0 p0 p1 p1 p1
def p247 := node 31 p1 p1 p1 p0 p0 p146 p246
def p248 := node 31 p1 p1 p1 p94 p1 p1 p247
def p249 := node 31 p1 p59 p1 p41 p0 p0 p1
def p250 := node 31 p1 p0 p35 p249 p0 p0 p1
def p251 := node 31 p0 p1 p250 p1 p1 p1 p1
def p252 := node 31 p1 p1 p248 p251 p0 p0 p0
def p253 := node 31 p0 p0 p0 p215 p1 p1 p1
def p254 := node 31 p1 p0 p0 p0 p0 p0 p0
def p255 := node 31 p1 p1 p155 p35 p245 p254 p0
def p256 := node 31 p1 p1 p1 p1 p255 p1 p1
def p257 := node 31 p1 p59 p0 p0 p10 p1 p1
def p258 := node 31 p1 p1 p257 p59 p0 p0 p0
def p259 := node 31 p0 p253 p256 p258 p0 p1 p1
def p260 := node 31 p23 p10 p0 p0 p0 p0 p1
def p261 := node 31 p1 p0 p10 p260 p0 p1 p1
def p262 := node 31 p0 p6 p19 p10 p1 p1 p1
def p263 := node 31 p259 p261 p1 p262 p1 p1 p1
def p264 := node 31 p0 p0 p0 p0 p252 p263 p1
def p265 := node 31 p0 p0 p0 p0 p0 p0 p1
def p266 := node 31 p59 p265 p0 p0 p0 p1 p1
def p267 := node 31 p1 p266 p0 p41 p0 p0 p1
def p268 := node 31 p1 p23 p0 p267 p1 p19 p1
def p269 := node 31 p1 p1 p1 p155 p1 p41 p140
def p270 := node 31 p269 p0 p0 p0 p0 p1 p1
def p271 := node 31 p155 p0 p0 p0 p0 p1 p1
def p272 := node 31 p271 p0 p1 p0 p1 p1 p1
def p273 := node 31 p270 p41 p1 p272 p1 p1 p1
def p274 := node 31 p1 p1 p1 p273 p1 p1 p1
def p275 := node 31 p1 p0 p0 p59 p268 p161 p274
def p276 := node 31 p1 p1 p1 p1 p1 p79 p10
def p277 := node 31 p1 p1 p0 p0 p0 p276 p19
def p278 := node 31 p1 p1 p1 p264 p275 p277 p0
def p279 := node 31 p1 p1 p1 p244 p0 p2 p278
def p280 := node 31 p1 p1 p1 p155 p0 p1 p1
def p281 := node 27 p155 p0 p0 p0 p140 p0 p1
def p282 := node 31 p1 p281 p0 p140 p0 p1 p1
def p283 := node 15 p1 p1 p155 p0 p0 p0 p0
def p284 := node 31 p1 p1 p1 p0 p0 p283 p0
def p285 := node 31 p1 p1 p1 p280 p282 p41 p284
def p286 := node 31 p0 p0 p204 p1 p1 p1 p1
def p287 := node 31 p1 p1 p285 p286 p0 p0 p0
def p288 := node 29 p0 p0 p0 p215 p1 p1 p1
def p289 := node 28 p0 p0 p0 p0 p0 p1 p1
def p290 := node 15 p1 p1 p0 p289 p0 p0 p0
def p291 := node 31 p1 p1 p1 p1 p290 p1 p1
def p292 := node 31 p1 p265 p0 p0 p10 p1 p1
def p293 := node 31 p1 p1 p292 p0 p0 p0 p0
def p294 := node 31 p0 p288 p291 p293 p0 p1 p1
def p295 := node 31 p23 p59 p0 p0 p0 p0 p1
def p296 := node 31 p1 p0 p59 p295 p0 p1 p1
def p297 := node 27 p0 p0 p0 p0 p0 p0 p1
def p298 := node 31 p1 p0 p0 p297 p0 p0 p1
def p299 := node 31 p1 p1 p1 p1 p1 p298 p0
def p300 := node 31 p0 p0 p299 p10 p1 p1 p1
def p301 := node 31 p294 p296 p1 p300 p1 p1 p1
def p302 := node 31 p0 p0 p0 p0 p287 p301 p1
def p303 := node 30 p0 p0 p0 p0 p0 p1 p1
def p304 := node 31 p1 p155 p219 p0 p0 p1 p1
def p305 := node 31 p1 p1 p1 p0 p0 p304 p0
def p306 := node 31 p1 p155 p0 p185 p0 p305 p1
def p307 := node 31 p1 p1 p1 p272 p1 p1 p1
def p308 := node 31 p1 p0 p0 p303 p306 p161 p307
def p309 := node 31 p1 p1 p155 p0 p0 p0 p0
def p310 := node 31 p1 p155 p0 p215 p0 p309 p1
def p311 := node 15 p1 p1 p1 p0 p0 p0 p0
def p312 := node 15 p1 p1 p0 p0 p0 p0 p311
def p313 := node 31 p0 p0 p140 p10 p1 p1 p1
def p314 := node 31 p1 p1 p1 p0 p310 p312 p313
def p315 := node 31 p1 p1 p0 p0 p0 p314 p19
def p316 := node 31 p1 p1 p1 p302 p308 p315 p0
def p317 := node 31 p1 p1 p1 p0 p0 p2 p316
def p318 := node 30 p1 p0 p0 p0 p0 p1 p1
def p319 := node 31 p1 p1 p1 p155 p318 p185 p155
def p320 := node 31 p1 p1 p319 p0 p0 p0 p0
def p321 := node 29 p0 p0 p0 p0 p1 p1 p1
def p322 := node 30 p0 p321 p265 p0 p0 p1 p1
def p323 := node 31 p322 p0 p1 p10 p1 p1 p1
def p324 := node 27 p0 p0 p0 p0 p320 p323 p1
def p325 := node 26 p0 p0 p0 p0 p0 p0 p1
def p326 := node 26 p155 p0 p0 p0 p0 p0 p1
def p327 := node 23 p1 p155 p0 p326 p0 p0 p10
def p328 := node 15 p1 p1 p0 p0 p0 p0 p0
def p329 := node 26 p0 p0 p0 p0 p328 p1 p1
def p330 := node 31 p329 p0 p0 p10 p1 p1 p1
def p331 := node 23 p1 p0 p0 p325 p327 p140 p330
def p332 := node 30 p1 p1 p0 p0 p0 p0 p0
def p333 := node 31 p1 p1 p1 p324 p331 p332 p0
def p334 := node 31 p1 p1 p1 p0 p0 p0 p333

theorem c13 : check 3 G p1 p1 p4=true :=
  by decide +kernel
theorem c12 : check 4 G p1 p4 p9=true :=
  by decide +kernel
theorem c11 : check 5 G (guard 2) p9 p15=true :=
  by decide +kernel
theorem c10 : check 7 G (guard 2) p15 p22=true :=
  by decide +kernel
theorem c9 : check 9 G (guard 2) p22 p37=true :=
  by decide +kernel
theorem c8 : check 9 G (guard 2) p37 p57=true :=
  by decide +kernel
theorem c7 : check 9 G (guard 2) p57 p90=true :=
  by decide +kernel
theorem c6 : check 9 G (guard 2) p90 p131=true :=
  by decide +kernel
theorem c5 : check 9 G (guard 2) p131 p179=true :=
  by decide +kernel
theorem c4 : check 9 G (guard 2) p179 p234=true :=
  by decide +kernel
theorem c3 : check 9 G (guard 2) p234 p279=true :=
  by decide +kernel
theorem c2 : check 8 G (guard 1) p279 p317=true :=
  by decide +kernel
theorem c1 : check 8 G (guard 1) p317 p334=true :=
  by decide +kernel
theorem c0 : check 6 G (guard 1) p334 p0=true :=
  by decide +kernel

end Second
open Second in
theorem twoByEleven : Bound 2 11 := by
  intro w h
  apply Classical.byContradiction
  intro e
  have r13 := sound c13 (h 13) (always _) (always _)
  have r12 := sound c12 (h 12) (always _) r13
  have r11 := sound c11 (h 11) (block 0 2 noneYet h e 11 (by decide)) r12
  have r10 := sound c10 (h 10) (block 0 2 noneYet h e 10 (by decide)) r11
  have r9 := sound c9 (h 9) (block 0 2 noneYet h e 9 (by decide)) r10
  have r8 := sound c8 (h 8) (block 0 2 noneYet h e 8 (by decide)) r9
  have r7 := sound c7 (h 7) (block 0 2 noneYet h e 7 (by decide)) r8
  have r6 := sound c6 (h 6) (block 0 2 noneYet h e 6 (by decide)) r7
  have r5 := sound c5 (h 5) (block 0 2 noneYet h e 5 (by decide)) r6
  have r4 := sound c4 (h 4) (block 0 2 noneYet h e 4 (by decide)) r5
  have r3 := sound c3 (h 3) (block 0 2 noneYet h e 3 (by decide)) r4
  have r2 := sound c2 (h 2) (block 1 1 firstBound h e 2 (by decide)) r3
  have r1 := sound c1 (h 1) (block 1 1 firstBound h e 1 (by decide)) r2
  have r0 := sound c0 (h 0) (block 1 1 firstBound h e 0 (by decide)) r1
  exact never _ r0

#print axioms twoByEleven
end Quaternary
