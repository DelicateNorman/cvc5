; komm test_code_properties.py:18
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d") (str.to_re "e") (str.to_re "f") (str.to_re "g") (str.to_re "h") (str.to_re "i")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "010") "c" "") "d" "0110010") "e" "") "f" "01100110010") "g" "") "h" "011001100110") "i" "") (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "100") "d" "") "e" "1100100") "f" "") "g" "11001100100") "h" "") "i" "110011001100")))
(check-sat)
