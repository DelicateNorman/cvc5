; komm test_code_properties.py:48
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d") (str.to_re "e") (str.to_re "f") (str.to_re "g") (str.to_re "h") (str.to_re "i") (str.to_re "j")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "0110010") "c" "") "d" "010010") "e" "") "f" "01100110") "g" "") "h" "01100110010") "i" "") "j" "111") (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "1100100") "d" "") "e" "100100") "f" "") "g" "11001100") "h" "") "i" "11001100100") "j" "1110100")))
(check-sat)
