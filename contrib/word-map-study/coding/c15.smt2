; komm test_code_properties.py:96
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d") (str.to_re "e") (str.to_re "f") (str.to_re "g") (str.to_re "h") (str.to_re "i") (str.to_re "j") (str.to_re "k") (str.to_re "l")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "0100110") "c" "") "d" "01100100100110") "e" "") "f" "011001001100110") "g" "") "h" "011001100110") "i" "") "j" "011001100110010") "k" "") "l" "111") (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "1001100") "d" "") "e" "11001001001100") "f" "") "g" "110010011001100") "h" "") "i" "110011001100") "j" "") "k" "110011001100100") "l" "1110100")))
(check-sat)
