/******************************************************************************
 * Experimental one-sided emptiness check for string constraints.
 ******************************************************************************/
#include "cvc5_private.h"

#ifndef CVC5__THEORY__STRINGS__RESIDUAL_H
#define CVC5__THEORY__STRINGS__RESIDUAL_H

#include "expr/node.h"
#include "proof/proof.h"
#include "smt/env.h"

namespace cvc5::internal::theory::strings {

/** One-sided precheck. False means no information; continue normal solving. */
bool residualConflict(Env& env,
                      const std::vector<Node>& assertions,
                      CDProof* proof = nullptr);
/** Replay the supplied certificate, without calling the search procedure. */
Node checkResidualProof(Env& env,
                        ProofRule id,
                        const std::vector<Node>& children,
                        const std::vector<Node>& args);

}  // namespace cvc5::internal::theory::strings
#endif
