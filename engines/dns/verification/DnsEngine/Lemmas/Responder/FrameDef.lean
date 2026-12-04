import DnsEngine.Inv.Responder.Run

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderBare

variable {M Z R B O S X : Type}

/-- What an answer may change of the server: the contents of the stage and
sections arenas (not their lengths) and the encoder's scratch. -/
def Frame (MI : responder.Memory M Z R B O S X) (s s' : responder.Server M Z R B O S X) : Prop :=
  ∃ t t2 sc, s' = { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc } ∧
    (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length) ∧
    (∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length)

/-- An answer that changes only the frame serves the same data. -/
theorem Frame.data {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    (h : Frame MI s s') : dataOf MI s' = dataOf MI s := by
  obtain ⟨t, t2, sc, _hr1⟩ := h; obtain ⟨rfl, -, -⟩ := _hr1
  rfl


end DnsResponderBare
