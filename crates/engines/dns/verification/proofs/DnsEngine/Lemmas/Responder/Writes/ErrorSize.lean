import DnsEngine.Effect.Responder.Resolve.ErrorReply
import DnsEngine.Lemmas.Responder.Finish.Always
import DnsEngine.Lemmas.Responder.Read.ExpandAgain

/-! # How long an error reply is

An error reply to a query has as many octets whatever its RCODE is (`ErrorSize`): it has the header, the question if that was read, and an OPT
record if the query has one. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsEffect.Responder.Resolve DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X} {query : Slice U8}
  {q : responder.read.Query}

/-- The length of the name in an error reply to `q`, when the stage has `stage` octets, or `none` if the reply has no question. -/
inductive Echoed (query : Slice U8) (q : responder.read.Query) (stage : Nat) : Option Usize → Prop
  | not {op : U16} (opcode : responder.read.Query.opcode q = ok op) (noEcho : echoB q op = false) : Echoed query q stage none
  | noQuestion (first : q.first = none) : Echoed query q stage none
  | expanded {op : U16} {asked : responder.read.Asked} {st st1 : Slice U8} {len : Option Usize}
      (opcode : responder.read.Query.opcode q = ok op) (echo : echoB q op = true) (first : q.first = some asked) (isStage : st.length = stage)
      (expand : responder.read.expand query asked.name.start st 0#usize = ok (len, st1)) : Echoed query q stage len

theorem Echoed.unique {stage : Nat} {len len' : Option Usize} (is : Echoed query q stage len) (is' : Echoed query q stage len') : len = len' := by
  have clash {op op' : U16} (opcode : responder.read.Query.opcode q = ok op) (no : echoB q op = false)
      (opcode' : responder.read.Query.opcode q = ok op') (echo : echoB q op' = true) : False := by
    cases DnsEffect.Lib.ok_inj (opcode.symm.trans opcode')
    simp [no] at echo
  cases is with
  | not opcode no =>
    cases is' with
    | not | noQuestion => rfl
    | expanded opcode' echo => exact (clash opcode no opcode' echo).elim
  | noQuestion none_ =>
    cases is' with
    | not | noQuestion => rfl
    | expanded _ _ first => cases none_.symm.trans first
  | expanded opcode echo first isStage expand =>
    cases is' with
    | not opcode' no => exact (clash opcode' no opcode echo).elim
    | noQuestion none_ => cases none_.symm.trans first
    | expanded _ _ first' isStage' expand' =>
      cases first.symm.trans first'
      exact DnsResponderEcho.expand_again expand' expand (isStage.trans isStage'.symm)

/-- An error reply to `q` from the server `s` has `size` octets. -/
def ErrorSize (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (query : Slice U8) (q : responder.read.Query)
    (size : Nat) : Prop :=
  ∃ st len, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧ Echoed query q st.length len ∧
    size = 12 + len.elim 0 (·.val + 4) + if q.opt_present then 11 else 0

theorem ErrorSize.unique {size size' : Nat} (is : ErrorSize MI s query q size) (frame : DnsResponderBare.Frame MI s s')
    (is' : ErrorSize MI s' query q size') : size = size' := by
  obtain ⟨_, _, view, echoed, rfl⟩ := is
  obtain ⟨_, _, view', echoed', rfl⟩ := is'
  obtain ⟨_, _, _, by_⟩ := frame
  obtain ⟨_, again, same⟩ := by_.stage _ view
  obtain rfl := by_.eq
  cases DnsEffect.Lib.ok_inj (again.symm.trans view')
  rw [echoed.unique (same ▸ echoed')]

/-- `finish` writes a reply without records whole, or says that it finds no room for it. -/
theorem bare_finish (hlaw : DnsResponderArena.MemoryLawful MI) {rp : responder.write.Reply} {qs : List Dns.Question} {on : responder.Transport}
    {out : Slice U8} (is : Sendable MI s q rp qs [] [] [] []) (unblocked : rp.blocked = false) (short : out.length + 65600 ≤ Usize.max) :
    ∃ outcome s' out', responder.write.Server.finish MI s q rp on .AsNeeded out = ok (outcome, s', out') ∧
      WholeOrNoRoom (messageOf s.config.udp_payload q rp qs [] [] []) out out' outcome := by
  obtain ⟨_, _, -, enough, chosen, -, sends⟩ := is.as_needed hlaw on
  obtain rfl := chosen.eq_whole ((is.question_few unblocked).trans (by omega))
  obtain ⟨_, _, _, finish, said, -⟩ := sends short
  exact ⟨_, _, _, finish, said⟩

theorem bare_length {rp : responder.write.Reply} {qs : List Dns.Question} (is : Sendable MI s q rp qs [] [] [] []) (unblocked : rp.blocked = false) :
    (Dns.Encode.message (messageOf s.config.udp_payload q rp qs [] [] [])).length = headSize rp + if rp.opt then 11 else 0 := by
  have length := is.bare_length false
  rwa [bareOf, ← unblocked] at length

end DnsResponderWrites
