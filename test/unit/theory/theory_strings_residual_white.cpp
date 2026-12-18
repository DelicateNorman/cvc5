/******************************************************************************
 * White-box tests for checked residual graph certificates.
 ******************************************************************************/
#include "proof/proof_node_manager.h"
#include "test_smt.h"
#include "theory/strings/residual.h"
#include "util/string.h"

namespace cvc5::internal::test {

class TestStringsResidual : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setLogic(std::string("QF_S"));
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();
  }
};

TEST_F(TestStringsResidual, replay)
{
  auto& nm = *d_nodeManager;
  auto& env = d_slvEngine->getEnv();
  auto* pc = env.getProofNodeManager()->getChecker();
  auto str = [&](const char* s) { return nm.mkConst(String(s)); };
  Node x = nm.mkVar("x", nm.stringType());
  Node y = nm.mkVar("y", nm.stringType());
  Node a = str("a");
  Node f = nm.mkConst(false);
  Node star =
      nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::STRING_TO_REGEXP, a));
  Node mem = nm.mkNode(Kind::STRING_IN_REGEXP, x, star);
  auto cat = [&](Node l, Node r) {
    return nm.mkNode(Kind::STRING_CONCAT, l, r);
  };
  auto commute = [&](Node z) { return cat(z, a).eqNode(cat(a, z)); };
  auto replay = [&](const char* tape, Node goal) {
    return pc->checkDebug(
        ProofRule::STRING_RESIDUAL, {mem}, {x, goal, str(tape)});
  };
  // Fresh character goes to bottom, 'a' loops back to state 1.
  EXPECT_EQ(replay("0,1,;", commute(x)), commute(x));
  for (const char* bad : {"",
                          "!",
                          "0,;",
                          "0,0,;",
                          "1,1,;",
                          "0,3,;",
                          "0,1,;0,1,;",
                          "0,1,;x",
                          "0,1,",
                          "0,1,;0"})
  {
    EXPECT_TRUE(replay(bad, commute(x)).isNull()) << bad;
  }
  EXPECT_TRUE(replay("0,1,;", commute(y)).isNull());
  EXPECT_TRUE(replay("0,1,;", f).isNull());  // empty input satisfies a*
  Node deq = cat(x, y).eqNode(cat(y, x)).notNode();
  auto periodic = [&](std::vector<Node> ps, Node w) {
    return pc->checkDebug(ProofRule::STRING_PERIODIC, ps, {w});
  };
  EXPECT_EQ(periodic({deq, commute(x), commute(y)}, a), f);
  EXPECT_TRUE(periodic({deq, commute(x)}, a).isNull());
  EXPECT_TRUE(periodic({deq, commute(x), commute(y)}, str("")).isNull());
  EXPECT_TRUE(periodic({deq, commute(x), commute(y)}, str("b")).isNull());
  Node wrong = cat(x, y).eqNode(cat(y, y)).notNode();
  EXPECT_TRUE(periodic({wrong, commute(x), commute(y)}, a).isNull());
}

}  // namespace cvc5::internal::test
