import Cpc.Api

def main (paths : List String) : IO Unit := do
  for path in paths do
    match Eo.logos_check_proof (← IO.FS.readFile path) with
    | .ok .correct => pure ()
    | .ok _ => throw (IO.userError s!"Rejected or incomplete: {path}")
    | .error msg => throw (IO.userError s!"{path}: {msg}")
  IO.println s!"{paths.length} CPC proofs accepted"
