import CoreProofs.Lemmas.Loop.Admissible
import StackProofs.Top.Glue.SocketUdpNotes
import FictionetStack.Groups.sockets_udp_UdpSockets_set_sizes_loop0
import FictionetStack.Groups.sockets_upper_SocketSet_report_failed_v6_loop
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_failed_v6
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_heads_loop
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_single_loop0

/-! # The loops that pull UDP, with the reports they take

Each native loop is a run of UDP's own pulls. The set it leaves is the native `note_error` run on
the refusals those pulls handed up (`UdpSetAfter`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P Rows Addr : Type}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpMem" => fictionet_layer_udp.memory.Memory UM U P Rows Addr
local notation "UdpTakes" =>
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- Pulls of UDP at one clock, and the reports they hand up, in order. -/
inductive UdpPulls (mem : UdpMem) (now : U64) : UdpState → List UdpLayerSim.Ab → UdpState → Prop where
  | nil (u : UdpState) : UdpPulls mem now u [] u
  | cons {u mid out : UdpState} {p : layer.Pulled UdpLayerSim.Ab} {reports : List UdpLayerSim.Ab}
      (pull : (UdpTakes mem).pull u now = ok (p, mid)) (rest : UdpPulls mem now mid reports out) :
      UdpPulls mem now u (pulledReports p ++ reports) out

/-- Pulls of UDP while it owes a refusal, and the reports they hand up, in order. -/
inductive UdpRefusalPulls (mem : UdpMem) (now : U64) : UdpState → List UdpLayerSim.Ab → UdpState → Prop where
  | done {u : UdpState} (noneErr : u.send_error = none) : UdpRefusalPulls mem now u [] u
  | step {u mid out : UdpState} {why : fictionet_interface_datagrams.SendRefusal}
      {p : layer.Pulled UdpLayerSim.Ab} {reports : List UdpLayerSim.Ab} (someErr : u.send_error = some why)
      (pull : (UdpTakes mem).pull u now = ok (p, mid)) (rest : UdpRefusalPulls mem now mid reports out) :
      UdpRefusalPulls mem now u (pulledReports p ++ reports) out

/-- What every pull keeps, a run of pulls keeps. -/
theorem UdpPulls.keeps {mem : UdpMem} {now : U64} {u out : UdpState} {reports : List UdpLayerSim.Ab}
    {Q : UdpState → Prop} (step : ∀ {v w p}, (UdpTakes mem).pull v now = ok (p, w) → Q v → Q w)
    (run : UdpPulls mem now u reports out) (start : Q u) : Q out := by
  induction run with
  | nil _ => exact start
  | cons pull _ ih => exact ih (step pull start)

namespace UdpRefusalPulls

variable {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {now : U64}
  {u out next : fictionet_layer_udp.Udp UM U P Rows Addr} {reports more : List UdpLayerSim.Ab}

theorem ends (run : UdpRefusalPulls mem now u reports out) : out.send_error = none := by
  induction run with
  | done noneErr => exact noneErr
  | step _ _ _ ih => exact ih

theorem toPulls (run : UdpRefusalPulls mem now u reports out) : UdpPulls mem now u reports out := by
  induction run with
  | done _ => exact .nil _
  | step _ pull _ ih => exact .cons pull ih

/-- Nothing owed: no pull. -/
theorem idle (noneErr : u.send_error = none) (run : UdpRefusalPulls mem now u reports out) :
    reports = [] ∧ out = u := by
  cases run with
  | done _ => exact ⟨rfl, rfl⟩
  | step someErr _ _ => rw [noneErr] at someErr; cases someErr

/-- UDP's pull is a function, so the run is fixed by where it starts. -/
theorem unique (run : UdpRefusalPulls mem now u reports out) (again : UdpRefusalPulls mem now u more next) :
    more = reports ∧ next = out := by
  induction run generalizing more with
  | done noneErr => exact again.idle noneErr
  | step someErr pull _ ih =>
    cases again with
    | done noneErr => rw [someErr] at noneErr; cases noneErr
    | step _ pull' rest' =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pull.symm.trans pull')
      obtain ⟨rfl, rfl⟩ := ih rest'
      exact ⟨rfl, rfl⟩

end UdpRefusalPulls

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "mem" => udp.fictionet_layer_udpmemoryMemoryInst

/-! ## `pull_all` -/

/-- A run of the set's own pulls, and what it did. -/
def UdpSetPulled (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64) (s s' : UdpSet) : Prop :=
  ∃ reports, UdpPulls udp.fictionet_layer_udpmemoryMemoryInst now s.udp reports s'.udp ∧
    UdpSetAfter udp s s' s'.udp reports

theorem UdpSetPulled.nil (now : U64) (s : UdpSet) : UdpSetPulled udp now s s := ⟨[], .nil _, .nil s s.udp⟩

theorem UdpSetPulled.once {now : U64} {s mid : UdpSet} {had : Bool}
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (had, mid)) : UdpSetPulled udp now s mid := by
  obtain ⟨p, pull, _, after⟩ := pull_once_inv once
  exact ⟨_, .cons pull (.nil _), by rw [List.append_nil]; exact after⟩

theorem UdpSetPulled.cons {now : U64} {s mid s' : UdpSet} {had : Bool}
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (had, mid)) (rest : UdpSetPulled udp now mid s') :
    UdpSetPulled udp now s s' := by
  obtain ⟨p, pull, _, after⟩ := pull_once_inv once
  obtain ⟨reports, pulls, last⟩ := rest
  exact ⟨_, .cons pull pulls, after.trans last⟩

/-- The set a `pull_heads_loop` or a `set_sizes_loop1` answers with, field by field. -/
abbrev udpSetOf (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
    Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize × U64 × U64 ×
    fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
    fictionet_layer_udp.memory.Config × UE × Usize × Usize × Usize ×
    Usize × Usize) : UdpSet :=
  { set := out.1,
    udp :=
      { rows := out.2.1, turn := out.2.2.1, chosen := out.2.2.2.1, source4 := out.2.2.2.2.1,
        source6 := out.2.2.2.2.2.1, addresses := out.2.2.2.2.2.2.1, size4_max := out.2.2.2.2.2.2.2.1,
        size6_max := out.2.2.2.2.2.2.2.2.1, send_error := out.2.2.2.2.2.2.2.2.2.1,
        send_error_at := out.2.2.2.2.2.2.2.2.2.2.1, ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.2.1,
        ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        config := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 },
    entries := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    count := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    queue_entries := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    queue_bytes := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    payload4_max := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    payload6_max := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- The set a `set_sizes_loop0` on `s` answers with, field by field: it leaves the payload limits. -/
abbrev udpSetOf0 (s : UdpSet) (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
    Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize × U64 × U64 ×
    fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
    fictionet_layer_udp.memory.Config × UE × Usize × Usize × Usize) :
    UdpSet :=
  { set := out.1,
    udp :=
      { rows := out.2.1, turn := out.2.2.1, chosen := out.2.2.2.1, source4 := out.2.2.2.2.1,
        source6 := out.2.2.2.2.2.1, addresses := out.2.2.2.2.2.2.1, size4_max := out.2.2.2.2.2.2.2.1,
        size6_max := out.2.2.2.2.2.2.2.2.1, send_error := out.2.2.2.2.2.2.2.2.2.1,
        send_error_at := out.2.2.2.2.2.2.2.2.2.2.1, ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.2.1,
        ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        config := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 },
    entries := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    count := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    queue_entries := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    queue_bytes := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    payload4_max := s.payload4_max,
    payload6_max := s.payload6_max }

/-- The set a `report_failed_v6_loop` answers with, field by field. Its last answer is whether the set may have
changed. -/
abbrev udpSetOfFailed (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
    Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize × U64 × U64 ×
    fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
    fictionet_layer_udp.memory.Config × UE × Usize × Usize × Usize ×
    Usize × Usize × Bool) : UdpSet :=
  { set := out.1,
    udp :=
      { rows := out.2.1, turn := out.2.2.1, chosen := out.2.2.2.1, source4 := out.2.2.2.2.1,
        source6 := out.2.2.2.2.2.1, addresses := out.2.2.2.2.2.2.1, size4_max := out.2.2.2.2.2.2.2.1,
        size6_max := out.2.2.2.2.2.2.2.2.1, send_error := out.2.2.2.2.2.2.2.2.2.1,
        send_error_at := out.2.2.2.2.2.2.2.2.2.2.1, ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.2.1,
        ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        config := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 },
    entries := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    count := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    queue_entries := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    queue_bytes := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    payload4_max := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    payload6_max := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }

theorem pull_heads_eq (s : UdpSet) (now : U64) : sockets.udp.UdpSockets.pull_heads udp s now =
    (do let out ← sockets.udp.UdpSockets.pull_heads_loop udp s now; ok (udpSetOf out)) := rfl

theorem pull_heads_pulled {s s' : UdpSet} {now : U64} (run : sockets.udp.UdpSockets.pull_heads udp s now = ok s') :
    UdpSetPulled udp now s s' := by
  have loop : ∀ s out, sockets.udp.UdpSockets.pull_heads_loop udp s now = ok out → UdpSetPulled udp now s (udpSetOf out) := by
    apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp now
      (motive := fun loop => ∀ s out, loop s = ok out → UdpSetPulled udp now s (udpSetOf out))
    · exact Loop.answers_admissible1 _
    · intro loop ih s out run
      obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
      cases had with
      | true => exact .cons once (ih mid out run)
      | false =>
        change (if mid.udp.turn = s.udp.turn then _ else _) = ok out at run
        split at run
        · cases Library.ok_inj run; exact .once once
        · exact .cons once (ih mid out run)
  rw [pull_heads_eq] at run
  obtain ⟨out, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact loop s out ran

theorem pull_single_pulled {s s' : UdpSet} {now : U64} (run : sockets.udp.UdpSockets.pull_single udp s now = ok s') :
    UdpSetPulled udp now s s' := by
  have loop0 : ∀ s s', sockets.udp.UdpSockets.pull_single_loop0 udp s now = ok s' → UdpSetPulled udp now s s' := by
    apply sockets.udp.UdpSockets.pull_single_loop0.fixpoint_induct udp now
      (motive := fun loop => ∀ s s', loop s = ok s' → UdpSetPulled udp now s s') (Loop.answers_admissible1 _)
    intro loop ih s s' run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases had with
    | true => exact .cons once (ih mid s' run)
    | false => cases Library.ok_inj run; exact .once once
  have loop1 : ∀ s s', sockets.udp.UdpSockets.pull_single_loop1 udp s now = ok s' → UdpSetPulled udp now s s' := by
    apply sockets.udp.UdpSockets.pull_single_loop1.fixpoint_induct udp now
      (motive := fun loop => ∀ s s', loop s = ok s' → UdpSetPulled udp now s s') (Loop.answers_admissible1 _)
    intro loop ih s s' run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases had with
    | true => exact .cons once (ih mid s' run)
    | false => cases Library.ok_inj run; exact .once once
  have loop2 : ∀ s s', sockets.udp.UdpSockets.pull_single_loop2 udp s now = ok s' → UdpSetPulled udp now s s' := by
    apply sockets.udp.UdpSockets.pull_single_loop2.fixpoint_induct udp now
      (motive := fun loop => ∀ s s', loop s = ok s' → UdpSetPulled udp now s s') (Loop.answers_admissible1 _)
    intro loop ih s s' run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases had with
    | true => exact .cons once (ih mid s' run)
    | false => cases Library.ok_inj run; exact .once once
  have loop3 : ∀ s s', sockets.udp.UdpSockets.pull_single_loop3 udp s now = ok s' → UdpSetPulled udp now s s' := by
    apply sockets.udp.UdpSockets.pull_single_loop3.fixpoint_induct udp now
      (motive := fun loop => ∀ s s', loop s = ok s' → UdpSetPulled udp now s s') (Loop.answers_admissible1 _)
    intro loop ih s s' run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases had with
    | true => exact .cons once (ih mid s' run)
    | false => cases Library.ok_inj run; exact .once once
  have loop4 : ∀ s s', sockets.udp.UdpSockets.pull_single_loop4 udp s now = ok s' → UdpSetPulled udp now s s' := by
    apply sockets.udp.UdpSockets.pull_single_loop4.fixpoint_induct udp now
      (motive := fun loop => ∀ s s', loop s = ok s' → UdpSetPulled udp now s s') (Loop.answers_admissible1 _)
    intro loop ih s s' run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases had with
    | true => exact .cons once (ih mid s' run)
    | false => cases Library.ok_inj run; exact .once once
  unfold sockets.udp.UdpSockets.pull_single at run
  dsimp only at run
  split at run
  · split at run
    · obtain ⟨sock, _, run⟩ := Library.bind_ok_inv run
      cases sock with
      | none => exact loop0 _ _ run
      | some sock =>
        obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
        cases head with
        | none => exact loop1 _ _ run
        | some head =>
          obtain ⟨ready, _, run⟩ := Library.bind_ok_inv run
          cases ready with
          | true => cases Library.ok_inj run; exact .nil now s
          | false => exact loop2 _ _ run
    · exact loop3 _ _ run
  · exact loop4 _ _ run

/-- `pull_all` is a run of UDP's own pulls. Their refusals are noted, in order, and nothing else in
the set's UDP part changes. -/
theorem pull_all_pulled {s s' : UdpSet} {now : U64} (run : sockets.udp.UdpSockets.pull_all udp s now = ok s') :
    ∃ reports, UdpPulls mem now s.udp reports s'.udp ∧ UdpSetAfter udp s s' s'.udp reports := by
  unfold sockets.udp.UdpSockets.pull_all at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact pull_single_pulled run
  · exact pull_heads_pulled run

/-! ## The drains of `set_sizes` -/

/-- A drain of the set's refusals, and what it did. -/
def UdpSetDrained (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64) (s s' : UdpSet) : Prop :=
  ∃ reports, UdpRefusalPulls udp.fictionet_layer_udpmemoryMemoryInst now s.udp reports s'.udp ∧
    UdpSetAfter udp s s' s'.udp reports

theorem UdpSetDrained.cons {now : U64} {s mid s' : UdpSet} {why : fictionet_interface_datagrams.SendRefusal}
    {had : Bool} (owed : s.udp.send_error = some why)
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (had, mid)) (rest : UdpSetDrained udp now mid s') :
    UdpSetDrained udp now s s' := by
  obtain ⟨p, pull, _, after⟩ := pull_once_inv once
  obtain ⟨reports, pulls, last⟩ := rest
  exact ⟨_, .step owed pull pulls, after.trans last⟩

/-- Nothing owed: the set stays. -/
theorem UdpSetDrained.idle {now : U64} {s s' : UdpSet} (owed : s.udp.send_error = none)
    (run : UdpSetDrained udp now s s') : s' = s := by
  obtain ⟨reports, pulls, after⟩ := run
  obtain ⟨rfl, same⟩ := pulls.idle owed
  rw [after.unnoted rfl, same]

private theorem stops {s : UdpSet} (owed : s.udp.send_error = none) :
    core.option.Option.is_some s.udp.send_error = false := by rw [owed]; rfl

theorem set_sizes_loop0_drained {s : UdpSet} {now : U64} {out} (run : sockets.udp.UdpSockets.set_sizes_loop0 udp s now = ok out) :
    UdpSetDrained udp now s (udpSetOf0 s out) := by
  revert run
  suffices all : ∀ s out, sockets.udp.UdpSockets.set_sizes_loop0 udp s now = ok out →
      UdpSetDrained udp now s (udpSetOf0 s out) from all s out
  apply sockets.udp.UdpSockets.set_sizes_loop0.fixpoint_induct udp now
    (motive := fun loop => ∀ s out, loop s = ok out → UdpSetDrained udp now s (udpSetOf0 s out))
    (Loop.answers_admissible1 _)
  intro loop ih s out run
  cases owed : s.udp.send_error with
  | none =>
    simp only [stops owed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
    subst out
    exact ⟨[], .done owed, .nil s s.udp⟩
  | some why =>
    simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    have rest := ih mid out run
    obtain ⟨_, _, _, after⟩ := pull_once_inv once
    have same : udpSetOf0 mid out = udpSetOf0 s out := by
      unfold udpSetOf0
      rw [after.payload4_max_eq, after.payload6_max_eq]
    rw [same] at rest
    exact .cons owed once rest

theorem set_sizes_loop1_drained {s : UdpSet} {now : U64} {out} (run : sockets.udp.UdpSockets.set_sizes_loop1 udp s now = ok out) :
    UdpSetDrained udp now s (udpSetOf out) := by
  revert run
  suffices all : ∀ s out, sockets.udp.UdpSockets.set_sizes_loop1 udp s now = ok out →
      UdpSetDrained udp now s (udpSetOf out) from all s out
  apply sockets.udp.UdpSockets.set_sizes_loop1.fixpoint_induct udp now
    (motive := fun loop => ∀ s out, loop s = ok out → UdpSetDrained udp now s (udpSetOf out))
    (Loop.answers_admissible1 _)
  intro loop ih s out run
  cases owed : s.udp.send_error with
  | none =>
    simp only [stops owed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
    subst out
    exact ⟨[], .done owed, .nil s s.udp⟩
  | some why =>
    simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    exact .cons owed once (ih mid out run)

/-- The other direction: a drain of UDP's refusals is what the set's loops do, for lawful entries. -/
theorem set_sizes_loops_of_pulls
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {now : U64} {u out : UdpState}
    {reports : List UdpLayerSim.Ab} (pulls : UdpRefusalPulls mem now u reports out) :
    ∀ s : UdpSet, s.udp = u → ∃ s' out0 out1, UdpSetAfter udp s s' out reports ∧
      sockets.udp.UdpSockets.set_sizes_loop0 udp s now = ok out0 ∧ udpSetOf0 s out0 = s' ∧
      sockets.udp.UdpSockets.set_sizes_loop1 udp s now = ok out1 ∧ udpSetOf out1 = s' := by
  induction pulls with
  | done owed =>
    rintro s rfl
    obtain ⟨out0, run0⟩ : ∃ out0, sockets.udp.UdpSockets.set_sizes_loop0 udp s now = ok out0 := by
      rw [sockets.udp.UdpSockets.set_sizes_loop0.eq_def]
      simp only [stops owed, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨out1, run1⟩ : ∃ out1, sockets.udp.UdpSockets.set_sizes_loop1 udp s now = ok out1 := by
      rw [sockets.udp.UdpSockets.set_sizes_loop1.eq_def]
      simp only [stops owed, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    exact ⟨s, out0, out1, .nil s s.udp, run0, (set_sizes_loop0_drained run0).idle owed,
      run1, (set_sizes_loop1_drained run1).idle owed⟩
  | step owed pull _ ih =>
    rintro s rfl
    obtain ⟨mid, once, first⟩ := pull_once_of_pull law s pull
    obtain ⟨s', out0, out1, last, run0, eq0, run1, eq1⟩ := ih mid first.udp_eq
    refine ⟨s', out0, out1, first.trans last, ?_, ?_, ?_, eq1⟩
    · rw [sockets.udp.UdpSockets.set_sizes_loop0.eq_def]
      simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, once, Std.bind_ok, uncurry_apply_pair]
      exact run0
    · rw [← eq0]; unfold udpSetOf0; rw [first.payload4_max_eq, first.payload6_max_eq]
    · rw [sockets.udp.UdpSockets.set_sizes_loop1.eq_def]
      simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, once, Std.bind_ok, uncurry_apply_pair]
      exact run1

/-- `set_sizes`, with its two loops read as sets. -/
theorem set_sizes_eq (s : UdpSet) (size4 size6 : Usize) (now : U64) :
    sockets.udp.UdpSockets.set_sizes udp s size4 size6 now = (do
      let out0 ← sockets.udp.UdpSockets.set_sizes_loop0 udp s now
      let sized ← fictionet_layer_udp.Udp.set_sizes mem (udpSetOf0 s out0).udp size4 size6
      let payload4 ← sockets.udp.payload_max size4 fictionet_layer_udp.LENGTH4_MAX
      let payload6 ← sockets.udp.payload_max size6 fictionet_layer_udp.LENGTH6_MAX
      let out1 ← sockets.udp.UdpSockets.set_sizes_loop1 udp
        { udpSetOf0 s out0 with udp := sized, payload4_max := payload4, payload6_max := payload6 } now
      ok (udpSetOf out1)) := rfl

/-! ## The failed IPv6 lookups -/

/-- `set_sizes` takes the refusals owed, sets the sizes, and takes the refusals the new sizes made. -/
theorem set_sizes_drained {s next : UdpSet} {size4 size6 : Usize} {now : U64}
    (run : sockets.udp.UdpSockets.set_sizes udp s size4 size6 now = ok next) :
    ∃ mid sized payload4 payload6, UdpSetDrained udp now s mid ∧
      fictionet_layer_udp.Udp.set_sizes mem mid.udp size4 size6 = ok sized ∧
      sockets.udp.payload_max size4 fictionet_layer_udp.LENGTH4_MAX = ok payload4 ∧
      sockets.udp.payload_max size6 fictionet_layer_udp.LENGTH6_MAX = ok payload6 ∧
      UdpSetDrained udp now { mid with udp := sized, payload4_max := payload4, payload6_max := payload6 } next := by
  rw [set_sizes_eq] at run
  obtain ⟨out0, loop0, run⟩ := Library.bind_ok_inv run
  obtain ⟨sized, resized, run⟩ := Library.bind_ok_inv run
  obtain ⟨payload4, max4, run⟩ := Library.bind_ok_inv run
  obtain ⟨payload6, max6, run⟩ := Library.bind_ok_inv run
  obtain ⟨out1, loop1, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨_, _, _, _, set_sizes_loop0_drained loop0, resized, max4, max6, set_sizes_loop1_drained loop1⟩

/-- The loop that takes the refusals a failed IPv6 lookup leaves. The set may have changed when UDP
owed one. -/
theorem report_failed_v6_loop_drained {s : UdpSet} {changed : Bool} {now : U64} {out}
    (run : sockets.upper.SocketSet.report_failed_v6_loop udp s changed now = ok out) :
    UdpSetDrained udp now s (udpSetOfFailed out) ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = (changed || s.udp.send_error.isSome) := by
  revert run
  suffices all : ∀ s changed out, sockets.upper.SocketSet.report_failed_v6_loop udp s changed now = ok out →
      UdpSetDrained udp now s (udpSetOfFailed out) ∧
        out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = (changed || s.udp.send_error.isSome) from all s changed out
  apply sockets.upper.SocketSet.report_failed_v6_loop.fixpoint_induct udp now
    (motive := fun loop => ∀ s changed out, loop s changed = ok out → UdpSetDrained udp now s (udpSetOfFailed out) ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = (changed || s.udp.send_error.isSome))
    (Loop.answers_admissible2 _)
  intro loop ih s changed out run
  cases owed : s.udp.send_error with
  | none =>
    simp only [stops owed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
    subst out
    exact ⟨⟨[], .done owed, .nil s s.udp⟩, by simp⟩
  | some why =>
    simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
    obtain ⟨⟨had, mid⟩, once, run⟩ := Library.bind_ok_inv run
    obtain ⟨rest, flag⟩ := ih mid true out run
    exact ⟨.cons owed once rest, by rw [flag]; simp⟩

/-- `failed_v6` on the set. Both transports are told, then UDP's refusals are drained and noted. The set may have
changed when UDP owed a refusal. -/
theorem socket_failed_v6_eq {TM TE B Runs TcpRows Owed : Type} {tcp : sockets.TcpMemory TM TE B Runs TcpRows Owed}
    {s after : sockets.SocketSet TM UM TE B Runs TcpRows Owed UE U P Rows Addr} {now hop : U64}
    (run : sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp s now hop = ok after) :
    ∃ host failed reports,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp.host now hop = ok host ∧
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        mem s.udp.udp now hop = ok failed ∧
      UdpRefusalPulls mem now failed reports after.udp.udp ∧
      UdpSetAfter udp s.udp after.udp after.udp.udp reports ∧
      after = { s with tcp := { s.tcp with host }, udp := after.udp,
                       arrived_changed := s.arrived_changed || failed.send_error.isSome } := by
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨failed, lost, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨reports, pulls, noted⟩, flag⟩ := report_failed_v6_loop_drained loop
  cases Library.ok_inj run
  exact ⟨host, failed, reports, told, lost, pulls, noted, by rw [← flag]⟩

#print axioms socket_failed_v6_eq
#print axioms pull_all_pulled
#print axioms set_sizes_loop0_drained
#print axioms set_sizes_loop1_drained
#print axioms set_sizes_loops_of_pulls
#print axioms set_sizes_eq
#print axioms report_failed_v6_loop_drained

end StackGlue
