; komm test_code_properties.py:102
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d") (str.to_re "e") (str.to_re "f") (str.to_re "g") (str.to_re "h") (str.to_re "i") (str.to_re "j")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "01100100110") "c" "") "d" "010010011001100110") "e" "") "f" "0100110010010") "g" "") "h" "0110") "i" "") "j" "111") (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "11001001100") "d" "") "e" "100100110011001100") "f" "") "g" "1001100100100") "h" "") "i" "1100") "j" "11101001100")))
(check-sat)
