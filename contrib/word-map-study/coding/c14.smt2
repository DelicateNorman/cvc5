; komm test_code_properties.py:90
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d") (str.to_re "e") (str.to_re "f") (str.to_re "g") (str.to_re "h")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "0110") "c" "") "d" "0110010010010010010") "e" "") "f" "010010") "g" "") "h" "111") (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "1100") "d" "") "e" "1100100100100100100") "f" "") "g" "100100") "h" "1110100100100100100")))
(check-sat)
