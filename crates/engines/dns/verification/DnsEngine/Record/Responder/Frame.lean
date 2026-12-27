import FictionetEngineDns

/-! # What an answer may change of the responder's server

`Frame MI s s'`: `s'` is `s` with new stage and sections arenas of the same
lengths and a new encoder scratch (`FrameBy` names the three). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderBare

variable {M Z R B O S X : Type}

/-- `s'` is `s` with the stage `t`, the sections `t2` and the scratch `sc`,
each arena keeping its length. -/
structure FrameBy (MI : responder.Memory M Z R B O S X) (s s' : responder.Server M Z R B O S X) (t : S) (t2 : X)
    (sc : fictionet_proto_dns.dns_message.Scratch) : Prop where
  eq : s' = { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc }
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length
  sections : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
    ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧ rs'.length = rs.length

/-- What an answer may change of the server: the contents of the stage and
sections arenas (not their lengths) and the encoder's scratch. -/
def Frame (MI : responder.Memory M Z R B O S X) (s s' : responder.Server M Z R B O S X) : Prop :=
  ∃ t t2 sc, FrameBy MI s s' t t2 sc

end DnsResponderBare
