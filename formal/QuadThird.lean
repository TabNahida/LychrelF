import QuadSecond

/-! Prefix implications. Rebuild with scripts/quad_layers.py. -/
namespace Quaternary
namespace Third
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

def p0 : Tree := .no
def p1 : Tree := .yes
def p2 := node 31 p1 p0 p1 p1 p1 p1 p1
def p3 := node 31 p1 p1 p1 p1 p0 p2 p1
def p4 := node 31 p1 p1 p1 p3 p1 p1 p1
def p5 := node 31 p1 p1 p1 p4 p1 p1 p1
def p6 := node 31 p0 p0 p1 p1 p1 p1 p1
def p7 := node 31 p1 p1 p0 p1 p1 p1 p1
def p8 := node 31 p1 p1 p1 p6 p1 p1 p7
def p9 := node 31 p1 p1 p1 p1 p0 p2 p8
def p10 := node 31 p1 p1 p1 p9 p1 p1 p1
def p11 := node 31 p1 p1 p1 p10 p1 p1 p1
def p12 := node 31 p1 p1 p1 p2 p1 p1 p1
def p13 := node 31 p1 p1 p1 p6 p12 p1 p7
def p14 := node 31 p1 p1 p1 p1 p0 p2 p13
def p15 := node 31 p1 p1 p1 p14 p0 p1 p1
def p16 := node 31 p1 p1 p1 p15 p1 p1 p1
def p17 := node 31 p1 p1 p1 p0 p0 p1 p1
def p18 := node 31 p0 p0 p0 p17 p1 p1 p1
def p19 := node 31 p1 p1 p1 p1 p0 p1 p1
def p20 := node 31 p1 p1 p1 p19 p1 p1 p1
def p21 := node 31 p1 p1 p1 p2 p20 p1 p1
def p22 := node 31 p1 p1 p1 p18 p21 p1 p7
def p23 := node 31 p1 p1 p1 p1 p0 p2 p22
def p24 := node 31 p0 p1 p1 p1 p1 p1 p1
def p25 := node 31 p0 p24 p1 p1 p1 p1 p1
def p26 := node 31 p1 p1 p1 p25 p1 p1 p7
def p27 := node 31 p1 p1 p1 p23 p0 p2 p26
def p28 := node 31 p1 p1 p1 p27 p1 p1 p1
def p29 := node 31 p0 p0 p0 p0 p1 p1 p1
def p30 := node 31 p0 p0 p0 p1 p1 p1 p1
def p31 := node 31 p30 p1 p1 p1 p1 p1 p1
def p32 := node 31 p1 p0 p0 p1 p1 p1 p1
def p33 := node 31 p1 p1 p1 p1 p1 p1 p0
def p34 := node 31 p1 p1 p1 p1 p1 p1 p33
def p35 := node 31 p1 p1 p1 p19 p1 p34 p1
def p36 := node 31 p1 p0 p31 p32 p35 p1 p1
def p37 := node 31 p1 p1 p1 p29 p36 p1 p7
def p38 := node 31 p1 p1 p1 p0 p0 p2 p37
def p39 := node 31 p1 p1 p1 p38 p0 p2 p13
def p40 := node 31 p1 p1 p1 p39 p1 p1 p1
def p41 := node 31 p1 p0 p0 p0 p0 p0 p1
def p42 := node 31 p1 p1 p0 p41 p0 p0 p1
def p43 := node 31 p1 p1 p1 p42 p1 p34 p1
def p44 := node 31 p1 p0 p0 p32 p43 p1 p1
def p45 := node 31 p1 p1 p0 p1 p0 p0 p1
def p46 := node 31 p1 p1 p1 p29 p44 p45 p0
def p47 := node 31 p1 p1 p1 p0 p0 p0 p46
def p48 := node 31 p1 p1 p1 p18 p21 p1 p0
def p49 := node 31 p1 p1 p1 p47 p0 p2 p48
def p50 := node 31 p1 p1 p1 p49 p1 p1 p1
def p51 := node 31 p1 p1 p1 p1 p1 p0 p0
def p52 := node 31 p0 p0 p0 p0 p51 p1 p1
def p53 := node 31 p1 p1 p1 p42 p1 p33 p1
def p54 := node 31 p1 p1 p1 p0 p1 p1 p1
def p55 := node 31 p1 p0 p0 p32 p53 p33 p54
def p56 := node 31 p1 p1 p0 p1 p0 p0 p0
def p57 := node 31 p1 p1 p1 p52 p55 p56 p0
def p58 := node 31 p1 p1 p1 p0 p0 p0 p57
def p59 := node 31 p6 p1 p1 p1 p1 p1 p1
def p60 := node 31 p1 p0 p59 p32 p35 p1 p1
def p61 := node 31 p1 p1 p1 p29 p60 p1 p0
def p62 := node 31 p1 p1 p1 p58 p0 p2 p61
def p63 := node 31 p1 p1 p1 p62 p1 p1 p1
def p64 := node 31 p25 p7 p1 p0 p1 p1 p1
def p65 := node 31 p0 p0 p0 p0 p51 p64 p1
def p66 := node 31 p0 p0 p0 p0 p0 p1 p1
def p67 := node 31 p1 p1 p0 p41 p1 p33 p1
def p68 := node 31 p1 p0 p1 p0 p1 p1 p1
def p69 := node 31 p1 p0 p0 p66 p67 p33 p68
def p70 := node 31 p1 p1 p1 p65 p69 p0 p0
def p71 := node 31 p1 p1 p1 p0 p0 p0 p70
def p72 := node 31 p1 p0 p0 p32 p0 p1 p1
def p73 := node 31 p1 p1 p72 p41 p0 p0 p1
def p74 := node 31 p1 p1 p1 p73 p1 p34 p1
def p75 := node 31 p1 p0 p0 p32 p74 p1 p1
def p76 := node 31 p1 p1 p1 p29 p75 p1 p0
def p77 := node 31 p1 p1 p1 p71 p0 p2 p76
def p78 := node 31 p1 p1 p1 p77 p1 p1 p1
def p79 := node 31 p1 p1 p1 p54 p1 p1 p1
def p80 := node 31 p1 p1 p79 p0 p0 p0 p0
def p81 := node 31 p25 p7 p33 p0 p1 p1 p1
def p82 := node 31 p0 p0 p0 p0 p80 p81 p1
def p83 := node 31 p1 p1 p54 p24 p0 p0 p0
def p84 := node 31 p1 p1 p0 p41 p0 p83 p1
def p85 := node 31 p1 p1 p0 p0 p1 p1 p0
def p86 := node 31 p1 p0 p0 p66 p84 p85 p0
def p87 := node 31 p1 p1 p0 p82 p86 p0 p0
def p88 := node 31 p1 p1 p1 p0 p0 p0 p87
def p89 := node 31 p1 p1 p54 p0 p0 p0 p0
def p90 := node 31 p1 p1 p1 p1 p1 p1 p89
def p91 := node 31 p1 p1 p1 p42 p1 p90 p1
def p92 := node 31 p1 p0 p0 p32 p91 p1 p1
def p93 := node 31 p1 p1 p1 p29 p92 p34 p0
def p94 := node 31 p1 p1 p1 p88 p0 p2 p93
def p95 := node 31 p1 p1 p1 p94 p0 p1 p1
def p96 := node 31 p1 p54 p0 p41 p0 p83 p1
def p97 := node 31 p1 p0 p0 p66 p96 p85 p0
def p98 := node 31 p1 p1 p0 p82 p97 p0 p0
def p99 := node 31 p1 p1 p1 p0 p0 p0 p98
def p100 := node 31 p66 p0 p0 p0 p1 p1 p1
def p101 := node 31 p1 p100 p0 p41 p0 p0 p1
def p102 := node 31 p1 p1 p0 p101 p1 p33 p1
def p103 := node 31 p1 p0 p0 p32 p102 p1 p1
def p104 := node 31 p1 p1 p1 p0 p0 p0 p1
def p105 := node 31 p0 p1 p1 p0 p1 p1 p1
def p106 := node 31 p1 p1 p104 p105 p0 p0 p0
def p107 := node 31 p1 p54 p0 p41 p0 p106 p1
def p108 := node 31 p1 p1 p1 p1 p0 p0 p1
def p109 := node 31 p1 p1 p1 p108 p1 p1 p1
def p110 := node 31 p1 p1 p1 p1 p1 p0 p1
def p111 := node 31 p1 p1 p1 p0 p0 p0 p0
def p112 := node 31 p1 p1 p1 p1 p0 p110 p111
def p113 := node 31 p1 p1 p0 p0 p109 p110 p112
def p114 := node 31 p0 p0 p0 p29 p1 p1 p1
def p115 := node 31 p1 p1 p0 p0 p107 p113 p114
def p116 := node 31 p1 p1 p1 p1 p33 p54 p1
def p117 := node 31 p1 p1 p1 p1 p116 p0 p0
def p118 := node 31 p1 p1 p0 p0 p0 p115 p117
def p119 := node 31 p1 p1 p1 p29 p103 p118 p0
def p120 := node 31 p1 p1 p1 p99 p0 p2 p119
def p121 := node 31 p1 p1 p1 p25 p1 p1 p0
def p122 := node 31 p1 p1 p1 p120 p0 p2 p121
def p123 := node 31 p1 p54 p0 p41 p0 p89 p1
def p124 := node 31 p1 p0 p0 p66 p123 p85 p0
def p125 := node 31 p1 p1 p0 p82 p124 p0 p0
def p126 := node 31 p1 p1 p1 p0 p0 p0 p125
def p127 := node 31 p1 p0 p0 p0 p1 p1 p1
def p128 := node 31 p1 p1 p54 p0 p0 p1 p1
def p129 := node 31 p1 p1 p1 p1 p1 p128 p0
def p130 := node 31 p1 p1 p0 p41 p19 p129 p1
def p131 := node 31 p1 p1 p1 p111 p1 p1 p1
def p132 := node 31 p1 p0 p0 p1 p0 p0 p1
def p133 := node 31 p1 p1 p0 p0 p132 p0 p0
def p134 := node 31 p131 p0 p0 p133 p1 p1 p1
def p135 := node 31 p54 p0 p0 p0 p0 p1 p1
def p136 := node 31 p1 p0 p0 p0 p0 p1 p1
def p137 := node 31 p135 p136 p0 p100 p1 p1 p1
def p138 := node 31 p134 p110 p0 p137 p1 p1 p1
def p139 := node 31 p1 p0 p0 p127 p130 p33 p138
def p140 := node 31 p1 p1 p1 p29 p139 p118 p0
def p141 := node 31 p1 p1 p1 p126 p0 p41 p140
def p142 := node 31 p1 p0 p0 p0 p54 p1 p1
def p143 := node 31 p1 p1 p1 p1 p1 p111 p1
def p144 := node 31 p1 p1 p1 p1 p142 p143 p33
def p145 := node 31 p1 p1 p1 p1 p1 p1 p144
def p146 := node 31 p1 p1 p1 p1 p1 p1 p145
def p147 := node 31 p1 p1 p1 p6 p12 p146 p0
def p148 := node 31 p1 p1 p1 p141 p0 p2 p147
def p149 := node 31 p1 p1 p79 p0 p0 p1 p0
def p150 := node 31 p0 p29 p1 p1 p1 p1 p1
def p151 := node 31 p150 p7 p33 p0 p1 p1 p1
def p152 := node 31 p0 p0 p0 p0 p149 p151 p1
def p153 := node 31 p1 p1 p0 p152 p124 p0 p0
def p154 := node 31 p1 p1 p1 p0 p0 p0 p153
def p155 := node 31 p1 p1 p0 p41 p19 p51 p1
def p156 := node 31 p1 p0 p0 p127 p155 p33 p138
def p157 := node 31 p1 p1 p1 p1 p0 p0 p0
def p158 := node 31 p1 p1 p0 p0 p109 p110 p157
def p159 := node 31 p1 p1 p0 p0 p107 p158 p114
def p160 := node 31 p1 p1 p0 p0 p0 p159 p117
def p161 := node 31 p1 p1 p1 p29 p156 p160 p0
def p162 := node 31 p1 p1 p1 p154 p0 p41 p161
def p163 := node 31 p0 p0 p0 p136 p1 p1 p1
def p164 := node 31 p1 p1 p0 p0 p2 p0 p0
def p165 := node 31 p1 p1 p41 p164 p1 p1 p1
def p166 := node 31 p165 p0 p0 p1 p1 p1 p1
def p167 := node 31 p1 p1 p0 p0 p0 p0 p1
def p168 := node 31 p166 p167 p1 p1 p0 p1 p1
def p169 := node 31 p1 p1 p1 p1 p1 p33 p1
def p170 := node 31 p1 p1 p0 p0 p1 p1 p1
def p171 := node 31 p1 p1 p1 p1 p170 p110 p0
def p172 := node 31 p1 p1 p1 p1 p109 p169 p171
def p173 := node 31 p1 p1 p1 p1 p1 p1 p172
def p174 := node 31 p24 p0 p0 p0 p0 p1 p1
def p175 := node 31 p0 p0 p1 p1 p108 p1 p1
def p176 := node 31 p1 p0 p6 p41 p0 p0 p1
def p177 := node 31 p0 p174 p175 p176 p1 p1 p1
def p178 := node 31 p1 p104 p0 p0 p0 p0 p1
def p179 := node 31 p1 p1 p0 p24 p1 p1 p1
def p180 := node 31 p0 p66 p1 p1 p1 p1 p1
def p181 := node 31 p180 p0 p0 p0 p1 p1 p1
def p182 := node 31 p177 p178 p179 p181 p1 p1 p1
def p183 := node 31 p1 p1 p1 p1 p1 p173 p182
def p184 := node 31 p1 p1 p0 p168 p0 p183 p145
def p185 := node 31 p1 p1 p1 p163 p21 p184 p0
def p186 := node 31 p1 p1 p1 p162 p0 p2 p185
def p187 := node 31 p1 p1 p54 p0 p0 p1 p0
def p188 := node 31 p1 p1 p33 p0 p1 p1 p1
def p189 := node 31 p1 p1 p0 p0 p187 p188 p1
def p190 := node 31 p1 p1 p0 p41 p0 p89 p1
def p191 := node 31 p1 p0 p0 p41 p190 p85 p0
def p192 := node 31 p1 p1 p0 p189 p191 p0 p1
def p193 := node 31 p1 p1 p1 p0 p0 p0 p192
def p194 := node 31 p17 p0 p0 p0 p0 p1 p1
def p195 := node 31 p194 p0 p0 p0 p1 p1 p1
def p196 := node 31 p134 p110 p0 p195 p1 p1 p1
def p197 := node 31 p1 p0 p0 p136 p155 p33 p196
def p198 := node 31 p1 p1 p1 p6 p197 p160 p0
def p199 := node 31 p1 p1 p1 p193 p0 p41 p198
def p200 := node 31 p0 p0 p167 p0 p1 p1 p1
def p201 := node 31 p1 p1 p1 p200 p0 p0 p0
def p202 := node 31 p1 p1 p201 p33 p0 p1 p1
def p203 := node 31 p1 p24 p1 p1 p1 p1 p1
def p204 := node 31 p1 p1 p1 p202 p203 p1 p0
def p205 := node 31 p24 p1 p1 p0 p1 p1 p1
def p206 := node 31 p1 p54 p66 p0 p0 p0 p1
def p207 := node 31 p1 p1 p0 p0 p1 p0 p1
def p208 := node 31 p79 p205 p6 p206 p207 p1 p1
def p209 := node 31 p1 p1 p1 p0 p1 p0 p0
def p210 := node 31 p1 p209 p0 p0 p1 p0 p1
def p211 := node 31 p54 p0 p1 p110 p0 p1 p1
def p212 := node 31 p211 p136 p1 p0 p1 p1 p1
def p213 := node 31 p208 p210 p1 p212 p1 p1 p1
def p214 := node 31 p1 p1 p1 p213 p1 p1 p1
def p215 := node 31 p1 p0 p59 p32 p35 p204 p214
def p216 := node 31 p1 p1 p1 p1 p109 p169 p157
def p217 := node 31 p1 p1 p1 p1 p1 p1 p216
def p218 := node 31 p1 p1 p1 p1 p1 p217 p182
def p219 := node 31 p1 p1 p0 p168 p0 p218 p145
def p220 := node 31 p1 p1 p1 p52 p215 p219 p0
def p221 := node 31 p1 p1 p1 p199 p0 p2 p220
def p222 := node 31 p1 p54 p0 p41 p19 p83 p1
def p223 := node 31 p1 p1 p1 p66 p222 p33 p196
def p224 := node 31 p1 p1 p111 p0 p0 p0 p0
def p225 := node 31 p1 p54 p0 p41 p0 p224 p1
def p226 := node 31 p1 p1 p0 p0 p0 p0 p157
def p227 := node 31 p1 p1 p0 p0 p0 p0 p0
def p228 := node 31 p0 p0 p227 p29 p1 p1 p1
def p229 := node 31 p1 p1 p0 p0 p225 p226 p228
def p230 := node 31 p1 p1 p0 p0 p0 p229 p117
def p231 := node 31 p1 p1 p1 p6 p223 p230 p0
def p232 := node 31 p1 p1 p1 p0 p0 p167 p231
def p233 := node 31 p29 p0 p110 p170 p1 p1 p1
def p234 := node 31 p1 p30 p1 p1 p0 p0 p1
def p235 := node 31 p54 p233 p234 p227 p33 p0 p1
def p236 := node 31 p0 p0 p0 p0 p29 p1 p1
def p237 := node 31 p1 p1 p236 p1 p1 p1 p1
def p238 := node 31 p1 p0 p29 p235 p237 p1 p1
def p239 := node 31 p1 p1 p1 p24 p1 p132 p0
def p240 := node 31 p1 p0 p239 p1 p1 p1 p1
def p241 := node 31 p0 p7 p34 p240 p1 p1 p1
def p242 := node 31 p25 p238 p1 p241 p1 p1 p1
def p243 := node 31 p0 p0 p0 p0 p51 p242 p1
def p244 := node 31 p79 p205 p6 p206 p167 p1 p1
def p245 := node 31 p211 p0 p1 p0 p1 p1 p1
def p246 := node 31 p244 p41 p1 p245 p1 p1 p1
def p247 := node 31 p1 p1 p1 p246 p1 p1 p1
def p248 := node 31 p1 p0 p0 p32 p74 p204 p247
def p249 := node 31 p1 p1 p1 p1 p1 p157 p1
def p250 := node 31 p1 p1 p1 p1 p109 p249 p157
def p251 := node 31 p1 p1 p1 p1 p1 p1 p250
def p252 := node 31 p0 p66 p41 p0 p1 p1 p1
def p253 := node 31 p252 p0 p0 p0 p1 p1 p1
def p254 := node 31 p177 p41 p170 p253 p1 p1 p1
def p255 := node 31 p1 p1 p1 p1 p1 p251 p254
def p256 := node 31 p1 p1 p0 p168 p0 p255 p145
def p257 := node 31 p1 p1 p1 p243 p248 p256 p0
def p258 := node 31 p1 p1 p1 p232 p0 p2 p257
def p259 := node 31 p1 p0 p0 p7 p1 p1 p1
def p260 := node 31 p1 p1 p1 p203 p0 p89 p1
def p261 := node 31 p17 p0 p0 p0 p1 p1 p1
def p262 := node 31 p261 p110 p0 p195 p1 p1 p1
def p263 := node 31 p1 p1 p1 p259 p260 p33 p262
def p264 := node 31 p1 p1 p1 p1 p263 p227 p1
def p265 := node 31 p1 p1 p1 p0 p0 p0 p264
def p266 := node 31 p1 p1 p1 p131 p1 p1 p1
def p267 := node 31 p0 p0 p1 p0 p1 p1 p1
def p268 := node 31 p29 p1 p33 p267 p1 p1 p1
def p269 := node 31 p1 p1 p1 p0 p0 p51 p268
def p270 := node 31 p1 p1 p1 p266 p1 p1 p269
def p271 := node 31 p1 p66 p1 p41 p0 p0 p1
def p272 := node 31 p1 p0 p24 p271 p0 p0 p1
def p273 := node 31 p0 p1 p272 p1 p1 p1 p1
def p274 := node 31 p1 p1 p270 p273 p0 p0 p0
def p275 := node 31 p66 p0 p0 p170 p1 p1 p1
def p276 := node 31 p54 p275 p0 p0 p33 p0 p1
def p277 := node 31 p1 p0 p29 p276 p237 p1 p1
def p278 := node 31 p0 p7 p33 p240 p1 p1 p1
def p279 := node 31 p25 p277 p1 p278 p1 p1 p1
def p280 := node 31 p0 p0 p0 p0 p274 p279 p1
def p281 := node 31 p1 p1 p1 p209 p1 p1 p1
def p282 := node 31 p29 p1 p1 p0 p1 p1 p1
def p283 := node 31 p281 p282 p6 p206 p0 p1 p1
def p284 := node 31 p0 p0 p0 p1 p0 p1 p1
def p285 := node 31 p111 p0 p284 p227 p0 p1 p1
def p286 := node 31 p285 p0 p1 p0 p1 p1 p1
def p287 := node 31 p283 p41 p1 p286 p1 p1 p1
def p288 := node 31 p1 p1 p1 p287 p1 p1 p1
def p289 := node 31 p1 p0 p0 p32 p91 p204 p288
def p290 := node 31 p1 p68 p0 p0 p0 p0 p1
def p291 := node 31 p166 p290 p1 p1 p0 p1 p1
def p292 := node 31 p1 p1 p1 p19 p0 p0 p1
def p293 := node 31 p1 p1 p1 p1 p109 p292 p111
def p294 := node 31 p1 p1 p1 p1 p1 p1 p293
def p295 := node 31 p0 p0 p0 p0 p0 p0 p1
def p296 := node 31 p0 p66 p295 p0 p0 p1 p1
def p297 := node 31 p296 p0 p0 p0 p1 p1 p1
def p298 := node 31 p177 p41 p0 p297 p1 p1 p1
def p299 := node 31 p1 p1 p1 p1 p1 p294 p298
def p300 := node 31 p1 p1 p1 p1 p1 p227 p1
def p301 := node 31 p1 p1 p1 p267 p142 p300 p157
def p302 := node 31 p1 p1 p1 p1 p1 p1 p301
def p303 := node 31 p1 p1 p0 p291 p0 p299 p302
def p304 := node 31 p1 p1 p1 p280 p289 p303 p0
def p305 := node 31 p1 p1 p1 p265 p0 p2 p304
def p306 := node 27 p0 p0 p0 p0 p0 p1 p1
def p307 := node 31 p306 p0 p0 p0 p1 p1 p1
def p308 := node 31 p1 p1 p1 p0 p0 p209 p307
def p309 := node 31 p1 p1 p1 p79 p1 p1 p308
def p310 := node 31 p1 p1 p309 p273 p0 p0 p0
def p311 := node 31 p0 p0 p0 p167 p1 p1 p1
def p312 := node 31 p1 p0 p0 p0 p0 p0 p0
def p313 := node 31 p1 p1 p0 p24 p306 p312 p0
def p314 := node 31 p1 p1 p1 p1 p313 p1 p1
def p315 := node 31 p1 p66 p0 p0 p29 p1 p1
def p316 := node 31 p1 p1 p315 p0 p0 p0 p0
def p317 := node 31 p0 p311 p314 p316 p0 p1 p1
def p318 := node 29 p0 p0 p0 p0 p0 p1 p1
def p319 := node 31 p318 p0 p0 p0 p1 p1 p1
def p320 := node 31 p54 p319 p0 p0 p33 p0 p1
def p321 := node 31 p1 p0 p29 p320 p237 p1 p1
def p322 := node 31 p1 p1 p0 p0 p41 p312 p0
def p323 := node 31 p0 p0 p322 p0 p1 p1 p1
def p324 := node 31 p0 p7 p33 p323 p1 p1 p1
def p325 := node 31 p317 p321 p1 p324 p1 p1 p1
def p326 := node 31 p0 p0 p0 p0 p310 p325 p1
def p327 := node 31 p66 p0 p0 p0 p0 p1 p1
def p328 := node 31 p1 p327 p0 p41 p0 p0 p1
def p329 := node 31 p1 p54 p0 p328 p1 p33 p1
def p330 := node 31 p1 p1 p1 p1 p19 p0 p0
def p331 := node 31 p1 p1 p201 p330 p0 p1 p1
def p332 := node 31 p1 p1 p1 p331 p203 p1 p0
def p333 := node 31 p1 p1 p1 p111 p1 p41 p0
def p334 := node 31 p29 p29 p0 p0 p1 p1 p1
def p335 := node 31 p333 p334 p6 p206 p0 p1 p1
def p336 := node 31 p0 p0 p295 p0 p0 p1 p1
def p337 := node 31 p336 p0 p1 p0 p1 p1 p1
def p338 := node 31 p335 p41 p1 p337 p1 p1 p1
def p339 := node 31 p1 p1 p1 p338 p1 p1 p1
def p340 := node 31 p1 p0 p0 p66 p329 p332 p339
def p341 := node 31 p0 p24 p1 p1 p0 p1 p1
def p342 := node 31 p30 p341 p41 p0 p1 p1 p1
def p343 := node 31 p342 p0 p0 p1 p1 p1 p1
def p344 := node 31 p343 p41 p1 p1 p0 p1 p1
def p345 := node 31 p1 p1 p1 p1 p1 p1 p157
def p346 := node 31 p0 p174 p295 p0 p1 p1 p1
def p347 := node 30 p0 p0 p0 p0 p0 p1 p1
def p348 := node 27 p0 p0 p0 p0 p0 p0 p1
def p349 := node 31 p0 p347 p348 p0 p0 p1 p1
def p350 := node 31 p349 p0 p0 p114 p1 p1 p1
def p351 := node 31 p346 p41 p179 p350 p1 p1 p1
def p352 := node 31 p1 p1 p1 p1 p1 p345 p351
def p353 := node 31 p1 p1 p0 p344 p0 p352 p33
def p354 := node 31 p1 p1 p1 p326 p340 p353 p0
def p355 := node 31 p1 p1 p1 p0 p0 p2 p354
def p356 := node 31 p1 p1 p1 p111 p0 p1 p1
def p357 := node 27 p111 p0 p0 p0 p227 p0 p1
def p358 := node 31 p1 p357 p0 p227 p0 p1 p1
def p359 := node 15 p1 p1 p111 p0 p0 p0 p0
def p360 := node 31 p1 p1 p1 p0 p0 p359 p29
def p361 := node 31 p1 p1 p1 p356 p358 p41 p360
def p362 := node 31 p0 p0 p348 p0 p0 p0 p1
def p363 := node 23 p1 p0 p0 p362 p0 p0 p1
def p364 := node 31 p0 p0 p363 p1 p1 p1 p1
def p365 := node 31 p1 p1 p361 p364 p0 p0 p0
def p366 := node 29 p0 p0 p0 p167 p1 p1 p1
def p367 := node 28 p0 p0 p0 p0 p0 p1 p1
def p368 := node 15 p1 p1 p0 p367 p0 p0 p0
def p369 := node 31 p1 p1 p1 p1 p368 p1 p1
def p370 := node 31 p1 p295 p0 p0 p29 p1 p1
def p371 := node 31 p1 p1 p370 p0 p0 p0 p0
def p372 := node 31 p0 p366 p369 p371 p0 p1 p1
def p373 := node 31 p318 p0 p0 p0 p29 p1 p1
def p374 := node 15 p1 p1 p0 p0 p0 p0 p0
def p375 := node 31 p54 p373 p0 p0 p374 p0 p1
def p376 := node 31 p1 p0 p66 p375 p237 p1 p1
def p377 := node 27 p54 p0 p0 p0 p0 p0 p1
def p378 := node 31 p1 p0 p0 p377 p0 p1 p1
def p379 := node 31 p1 p0 p0 p348 p0 p0 p1
def p380 := node 31 p1 p1 p1 p1 p1 p379 p0
def p381 := node 31 p0 p378 p380 p29 p1 p1 p1
def p382 := node 31 p372 p376 p1 p381 p1 p1 p1
def p383 := node 31 p0 p0 p0 p0 p365 p382 p1
def p384 := node 27 p1 p0 p0 p0 p0 p0 p1
def p385 := node 31 p1 p111 p0 p0 p0 p1 p1
def p386 := node 31 p1 p1 p1 p0 p0 p385 p0
def p387 := node 31 p1 p111 p0 p384 p0 p386 p1
def p388 := node 23 p1 p54 p0 p0 p0 p0 p0
def p389 := node 31 p0 p0 p0 p388 p0 p1 p1
def p390 := node 15 p1 p1 p1 p0 p0 p0 p0
def p391 := node 31 p1 p389 p111 p390 p0 p1 p1
def p392 := node 31 p1 p1 p1 p391 p203 p1 p0
def p393 := node 29 p0 p0 p0 p0 p1 p1 p1
def p394 := node 29 p393 p0 p0 p0 p1 p1 p1
def p395 := node 31 p111 p394 p348 p0 p0 p1 p1
def p396 := node 31 p395 p41 p1 p0 p1 p1 p1
def p397 := node 31 p1 p1 p1 p396 p1 p1 p1
def p398 := node 31 p1 p0 p0 p347 p387 p392 p397
def p399 := node 31 p1 p1 p1 p383 p398 p227 p0
def p400 := node 31 p1 p1 p1 p0 p0 p0 p399
def p401 := node 30 p1 p0 p0 p0 p0 p1 p1
def p402 := node 31 p1 p1 p1 p111 p401 p384 p111
def p403 := node 31 p1 p1 p402 p0 p0 p0 p0
def p404 := node 30 p0 p393 p295 p0 p0 p1 p1
def p405 := node 30 p1 p1 p0 p0 p0 p0 p0
def p406 := node 31 p1 p0 p0 p348 p405 p1 p1
def p407 := node 31 p404 p406 p1 p29 p1 p1 p1
def p408 := node 27 p0 p0 p0 p0 p403 p407 p1
def p409 := node 26 p0 p0 p0 p0 p0 p0 p1
def p410 := node 26 p111 p0 p0 p0 p0 p0 p1
def p411 := node 23 p1 p111 p0 p410 p0 p0 p29
def p412 := node 23 p1 p0 p0 p409 p411 p227 p0
def p413 := node 31 p1 p1 p1 p408 p412 p0 p0
def p414 := node 31 p1 p1 p1 p0 p0 p0 p413

theorem c18 : check 4 G p1 p1 p5=true :=
  by decide +kernel
theorem c17 : check 5 G p1 p5 p11=true :=
  by decide +kernel
theorem c16 : check 6 G p1 p11 p16=true :=
  by decide +kernel
theorem c15 : check 7 G p1 p16 p28=true :=
  by decide +kernel
theorem c14 : check 8 G (guard 3) p28 p40=true :=
  by decide +kernel
theorem c13 : check 8 G (guard 3) p40 p50=true :=
  by decide +kernel
theorem c12 : check 8 G (guard 3) p50 p63=true :=
  by decide +kernel
theorem c11 : check 8 G (guard 3) p63 p78=true :=
  by decide +kernel
theorem c10 : check 8 G (guard 3) p78 p95=true :=
  by decide +kernel
theorem c9 : check 8 G (guard 3) p95 p122=true :=
  by decide +kernel
theorem c8 : check 8 G (guard 3) p122 p148=true :=
  by decide +kernel
theorem c7 : check 8 G (guard 3) p148 p186=true :=
  by decide +kernel
theorem c6 : check 8 G (guard 3) p186 p221=true :=
  by decide +kernel
theorem c5 : check 8 G (guard 2) p221 p258=true :=
  by decide +kernel
theorem c4 : check 8 G (guard 2) p258 p305=true :=
  by decide +kernel
theorem c3 : check 8 G (guard 1) p305 p355=true :=
  by decide +kernel
theorem c2 : check 8 G (guard 1) p355 p400=true :=
  by decide +kernel
theorem c1 : check 8 G (guard 1) p400 p414=true :=
  by decide +kernel
theorem c0 : check 6 G (guard 1) p414 p0=true :=
  by decide +kernel

end Third
open Third in
theorem threeByFourteen : Bound 3 14 := by
  intro w h
  apply Classical.byContradiction
  intro e
  have r18 := sound c18 (h 18) (always _) (always _)
  have r17 := sound c17 (h 17) (always _) r18
  have r16 := sound c16 (h 16) (always _) r17
  have r15 := sound c15 (h 15) (always _) r16
  have r14 := sound c14 (h 14) (block 0 3 noneYet h e 14 (by decide)) r15
  have r13 := sound c13 (h 13) (block 0 3 noneYet h e 13 (by decide)) r14
  have r12 := sound c12 (h 12) (block 0 3 noneYet h e 12 (by decide)) r13
  have r11 := sound c11 (h 11) (block 0 3 noneYet h e 11 (by decide)) r12
  have r10 := sound c10 (h 10) (block 0 3 noneYet h e 10 (by decide)) r11
  have r9 := sound c9 (h 9) (block 0 3 noneYet h e 9 (by decide)) r10
  have r8 := sound c8 (h 8) (block 0 3 noneYet h e 8 (by decide)) r9
  have r7 := sound c7 (h 7) (block 0 3 noneYet h e 7 (by decide)) r8
  have r6 := sound c6 (h 6) (block 0 3 noneYet h e 6 (by decide)) r7
  have r5 := sound c5 (h 5) (block 1 2 firstBound h e 5 (by decide)) r6
  have r4 := sound c4 (h 4) (block 1 2 firstBound h e 4 (by decide)) r5
  have r3 := sound c3 (h 3) (block 2 1 twoByEleven h e 3 (by decide)) r4
  have r2 := sound c2 (h 2) (block 2 1 twoByEleven h e 2 (by decide)) r3
  have r1 := sound c1 (h 1) (block 2 1 twoByEleven h e 1 (by decide)) r2
  have r0 := sound c0 (h 0) (block 2 1 twoByEleven h e 0 (by decide)) r1
  exact never _ r0

#print axioms threeByFourteen
end Quaternary
