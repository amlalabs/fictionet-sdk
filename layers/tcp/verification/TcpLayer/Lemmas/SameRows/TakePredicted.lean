import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.FindFiled
import TcpLayer.Effect.Tcp.FindInFlows
import TcpLayer.Effect.Tcp.FlowHolds
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck

/-! Fast-path row-agreement congruence lemmas for native TCP receive:
`find_filed`, `flow_holds`, `file`, `take_predicted_state_ack`, and
`take_predicted`.

Read-only and flow-table-only helpers (`find_filed`, `flow_holds`, `file`)
require zero storage laws. The predicted-header fast paths
(`take_predicted_state_ack` and `take_predicted`) perform at most one
`row_mut` borrow on the matched slot and never read `rows` again, so they
require only `RowsLawful rowOps` (via `Machines.Storage.RowsAgree.borrow`) and zero row
extensionality, preserving every non-row field of `Tcp`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpLayerSameRows

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem loopFirst_mono_pred {β : Type _} {n start : Usize}
    {SkipA SkipB : Usize → Prop} {HitA HitB : Usize → β → Prop} {dflt out : β}
    (hSkip : ∀ i, SkipA i → SkipB i) (hHit : ∀ i r, HitA i r → HitB i r)
    (run : Loop.LoopFirst n SkipA HitA dflt start out) :
    Loop.LoopFirst n SkipB HitB dflt start out := by
  cases run with
  | hit fromStart below before atHit =>
    exact .hit fromStart below (fun j h1 h2 => hSkip j (before j h1 h2)) (hHit _ _ atHit)
  | none all =>
    exact .none (fun j h1 h2 => hSkip j (all j h1 h2))

/-- Step a shared `Std.bind` prefix without inspecting the bound computation `m`. -/
theorem step_bind_rows {α γ : Type _} {m : Result α}
    {kL kR : α → Result (γ × Host)} {ans : γ} {next : Host} {P : C → Prop}
    (run : Std.bind m kL = ok (ans, next))
    (hk : ∀ a, kL a = ok (ans, next) → ∃ w, kR a = ok (ans, { next with rows := w }) ∧ P w) :
    ∃ w, Std.bind m kR = ok (ans, { next with rows := w }) ∧ P w := by
  obtain ⟨a, hm, hrest⟩ := Library.bind_ok_inv run
  rw [hm, bind_ok]
  exact hk a hrest

/-- Step the outermost `if` branch in O(1) without touching nested conditionals. -/
theorem step_ite_rows {γ : Type _} {p : Prop} [Decidable p]
    {tL eL tR eR : Result (γ × Host)} {ans : γ} {next : Host} {P : C → Prop}
    (run : (if p then tL else eL) = ok (ans, next))
    (ht : tL = ok (ans, next) → ∃ w, tR = ok (ans, { next with rows := w }) ∧ P w)
    (he : eL = ok (ans, next) → ∃ w, eR = ok (ans, { next with rows := w }) ∧ P w) :
    ∃ w, (if p then tR else eR) = ok (ans, { next with rows := w }) ∧ P w := by
  by_cases hp : p
  · rw [ite_eq_left hp] at run ⊢; exact ht run
  · rw [ite_eq_right hp] at run ⊢; exact he run

/-! ## Flow-table lookup and filing -/

/-- `Tcp.find_in_flows` reads only `flows` and `rows.row`, so row-agreeing tables
return the same slot. -/
theorem tcp_find_in_flows_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {count : Usize} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {out : Option Usize}
    (run : Tcp.find_in_flows tcp host count net sp dp = ok out) :
    Tcp.find_in_flows tcp { host with rows := other } count net sp dp = ok out := by
  have hAns : ∀ j m, TcpLayerFindFor.Answers tcp host.rows net sp dp j m →
      TcpLayerFindFor.Answers tcp other net sp dp j m :=
    TcpLayerFindFor.answers_of_rows (mem := tcp) fun j => (same.row j).symm
  refine (TcpEffect.find_in_flows_effect tcp { host with rows := other } count net sp dp out).mpr ?_
  exact loopFirst_mono_pred
    (fun i ⟨at_, he, hsk⟩ =>
      ⟨at_, he, hsk.elim Or.inl (fun ⟨k, ha, hne⟩ => Or.inr ⟨k, hAns at_ k ha, hne⟩)⟩)
    (fun i r ⟨at_, he, hlt, ha, hr⟩ => ⟨at_, he, hlt, hAns at_ .Connection ha, hr⟩)
    ((TcpEffect.find_in_flows_effect tcp host count net sp dp out).mp run)

/-- `Tcp.find_filed` reads only `rows.count`, `rows.row`, and `flows`, so
row-agreeing tables return the same slot. -/
theorem tcp_find_filed_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {out : Option Usize}
    (run : Tcp.find_filed tcp host net sp dp = ok out) :
    Tcp.find_filed tcp { host with rows := other } net sp dp = ok out := by
  have hAns : ∀ j m, TcpLayerFindFor.Answers tcp host.rows net sp dp j m →
      TcpLayerFindFor.Answers tcp other net sp dp j m :=
    TcpLayerFindFor.answers_of_rows (mem := tcp) fun j => (same.row j).symm
  refine (TcpEffect.find_filed_effect tcp { host with rows := other } net sp dp).mpr ?_
  cases (TcpEffect.find_filed_effect tcp host net sp dp).mp run with
  | first count hc hne ha =>
    exact .first count (same.count.symm.trans hc) hne (hAns 0#usize .Connection ha)
  | table count _ hc hother hlook =>
    exact .table count out (same.count.symm.trans hc)
      (hother.elim Or.inl (fun ⟨hne, m, ha, hneC⟩ => Or.inr ⟨hne, m, hAns 0#usize m ha, hneC⟩))
      (tcp_find_in_flows_rows same hlook)

/-- `Tcp.flow_holds` reads only `rows.row`, so row-agreeing tables return the
same Boolean. -/
theorem tcp_flow_holds_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {at_ bucket : Usize} {b : Bool}
    (run : Tcp.flow_holds tcp host at_ bucket = ok b) :
    Tcp.flow_holds tcp { host with rows := other } at_ bucket = ok b := by
  refine (TcpEffect.flow_holds_effect tcp { host with rows := other } at_ bucket b).mpr ?_
  cases (TcpEffect.flow_holds_effect tcp host at_ bucket b).mp run with
  | vacant hr => exact .vacant ((same.row at_).symm.trans hr)
  | idle row hr hi => exact .idle row ((same.row at_).symm.trans hr) hi
  | other row hr hl ho => exact .other row ((same.row at_).symm.trans hr) hl ho
  | holds row hr hl hh => exact .holds row ((same.row at_).symm.trans hr) hl hh

private theorem file_loop_rows {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {at_ bucket free way : Usize}
    {outcome : TcpEffect.FilingOutcome}
    (run : TcpEffect.FileLoopRun tcp host at_ bucket free way outcome next) :
    TcpEffect.FileLoopRun tcp { host with rows := other } at_ bucket free way outcome
      { next with rows := other } ∧ RowsAgree rowOps next.rows other := by
  induction run with
  | named below read => exact ⟨.named below read, same⟩
  | full past full => exact ⟨.full past full, same⟩
  | @placed free way out past space write =>
    refine ⟨.placed past space ?_, ?_⟩
    · unfold TcpEffect.writeFiledWay at write ⊢
      obtain ⟨⟨a, back⟩, h1, write⟩ := Library.bind_ok_inv write
      obtain ⟨i, h2, write⟩ := Library.bind_ok_inv write
      obtain ⟨a1, h3, write⟩ := Library.bind_ok_inv write
      cases Library.ok_inj write
      simp only [h1, h2, h3, bind_ok, uncurry_apply_pair]
    · unfold TcpEffect.writeFiledWay at write
      obtain ⟨⟨a, back⟩, _, write⟩ := Library.bind_ok_inv write
      obtain ⟨i, _, write⟩ := Library.bind_ok_inv write
      obtain ⟨a1, _, write⟩ := Library.bind_ok_inv write
      cases Library.ok_inj write
      exact same
  | @more free way named free1 next _ _ below read diff choose advance tail ih =>
    refine ⟨.more below read diff ?_ advance ih.1, ih.2⟩
    unfold TcpEffect.nextFreeWay at choose ⊢
    by_cases hf : free = FLOW_WAYS
    · rw [ite_eq_left hf] at choose ⊢
      obtain ⟨b, hb, choose⟩ := Library.bind_ok_inv choose
      rw [tcp_flow_holds_rows same hb, bind_ok]; exact choose
    · rw [ite_eq_right hf] at choose ⊢; exact choose

/-- `Tcp.file` updates only `flows` and reads rows only via `flow_holds`,
preserving every other field and `RowsAgree` with `other`. -/
theorem tcp_file_rows {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {at_ bucket : Usize}
    (run : Tcp.file tcp host at_ bucket = ok next) :
    Tcp.file tcp { host with rows := other } at_ bucket = ok { next with rows := other } ∧
      RowsAgree rowOps next.rows other := by
  cases (TcpEffect.file_effect tcp host at_ bucket).mp run with
  | skipped s c l =>
    exact ⟨(TcpEffect.file_effect tcp { host with rows := other } at_ bucket).mpr (.skipped s c l), same⟩
  | named s w c sm loop =>
    have h := file_loop_rows same loop
    exact ⟨(TcpEffect.file_effect tcp { host with rows := other } at_ bucket).mpr (.named s w c sm h.1), h.2⟩
  | full s c sm loop =>
    have h := file_loop_rows same loop
    exact ⟨(TcpEffect.file_effect tcp { host with rows := other } at_ bucket).mpr (.full s c sm h.1), h.2⟩
  | placed s w c sm loop =>
    have h := file_loop_rows same loop
    exact ⟨(TcpEffect.file_effect tcp { host with rows := other } at_ bucket).mpr (.placed s w c sm h.1), h.2⟩

/-! ## Predicted-header fast paths (`take_predicted_state_ack` and `take_predicted`) -/

local macro "peel_all " r:ident : tactic =>
  `(tactic| repeat (refine step_bind_rows $r (fun _ $r => ?_); try dsimp only at $r ⊢))

/-- `Tcp.take_predicted_state_ack` borrows `at_` at most once and never reads
`rows` again, so under `RowsLawful rowOps` it returns the exact same answer,
preserves every non-row field (including `reports_owed`), and preserves
`RowsAgree`. -/
theorem tcp_take_predicted_state_ack_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {at_ : Usize} {bytes : Slice U8} {now : U64} {ans : Option Arrived}
    (run : Tcp.take_predicted_state_ack tcp host at_ bytes now = ok (ans, next)) :
    ∃ written,
      Tcp.take_predicted_state_ack tcp { host with rows := other } at_ bytes now =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  unfold Tcp.take_predicted_state_ack at run ⊢
  dsimp only at run ⊢
  refine step_ite_rows run (fun run => ?_) (fun run => ?_)
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, rfl, same⟩
  · peel_all run
    obtain ⟨val, putL, putR, hMutL, hMutR, agreeBack⟩ := same.borrow law at_
    rw [hMutL, bind_ok] at run; rw [hMutR, bind_ok]
    simp only [uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨putR none, rfl, agreeBack⟩
    | some row =>
      peel_all run
      refine step_ite_rows run (fun run => ?_) (fun run => ?_)
      · peel_all run
        refine step_ite_rows run (fun run => ?_) (fun run => ?_)
        · peel_all run
          refine step_ite_rows run (fun run => ?_) (fun run => ?_)
          · peel_all run
            refine step_ite_rows run (fun run => ?_) (fun run => ?_)
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
              exact ⟨putR (some _), rfl, agreeBack _⟩
            · peel_all run
              refine step_ite_rows run (fun run => ?_) (fun run => ?_)
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                exact ⟨putR (some _), rfl, agreeBack _⟩
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                exact ⟨putR (some _), rfl, agreeBack _⟩
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨putR (some _), rfl, agreeBack _⟩
        · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some _), rfl, agreeBack _⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some _), rfl, agreeBack _⟩

/-- `Tcp.take_predicted` borrows `at_` once and either returns directly or
tail-calls `Tcp.take_predicted_state_ack` on the written-back host, so under
`RowsLawful rowOps` it returns the exact same answer, preserves every non-row
field, and preserves `RowsAgree`. -/
theorem tcp_take_predicted_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {at_ : Usize} {bytes : Slice U8} {seq_wire ack_wire w3 w4 : U32}
    {data_offset header_len : Usize} {flags : U8} {window : U16} {now : U64}
    {ans : Option Arrived}
    (run : Tcp.take_predicted tcp host at_ bytes seq_wire ack_wire w3 w4
      data_offset header_len flags window now = ok (ans, next)) :
    ∃ written,
      Tcp.take_predicted tcp { host with rows := other } at_ bytes seq_wire ack_wire w3 w4
        data_offset header_len flags window now = ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_predicted_eq] at run ⊢
  obtain ⟨val, putL, putR, hMutL, hMutR, agreeBack⟩ := same.borrow law at_
  rw [hMutL, bind_ok] at run; rw [hMutR, bind_ok]
  dsimp only at run ⊢
  cases val with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨putR none, rfl, agreeBack⟩
  | some row =>
    peel_all run
    refine step_ite_rows run (fun run => ?_) (fun run => ?_)
    · peel_all run
      refine step_ite_rows run (fun run => ?_) (fun run => ?_)
      · peel_all run
        refine step_ite_rows run (fun run => ?_) (fun run => ?_)
        · peel_all run
          refine step_ite_rows run (fun run => ?_) (fun run => ?_)
          · peel_all run
            refine step_ite_rows run (fun run => ?_) (fun run => ?_)
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
              exact ⟨putR (some _), rfl, agreeBack _⟩
            · peel_all run
              refine step_ite_rows run (fun run => ?_) (fun run => ?_)
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                exact ⟨putR (some _), rfl, agreeBack _⟩
              · peel_all run
                refine step_ite_rows run (fun run => ?_) (fun run => ?_)
                · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                  exact ⟨putR (some _), rfl, agreeBack _⟩
                · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                  exact ⟨putR (some _), rfl, agreeBack _⟩
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨putR (some _), rfl, agreeBack _⟩
        · peel_all run
          refine step_ite_rows run (fun run => ?_) (fun run => ?_)
          · peel_all run
            refine step_ite_rows run (fun run => ?_) (fun run => ?_)
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
              exact ⟨putR (some _), rfl, agreeBack _⟩
            · peel_all run
              refine step_ite_rows run (fun run => ?_) (fun run => ?_)
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                exact ⟨putR (some _), rfl, agreeBack _⟩
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
                exact ⟨putR (some _), rfl, agreeBack _⟩
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨putR (some _), rfl, agreeBack _⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some _), rfl, agreeBack _⟩
    · peel_all run
      refine step_ite_rows run (fun run => ?_) (fun run => ?_)
      · exact tcp_take_predicted_state_ack_rows law (host := { host with rows := putL (some _) })
          (agreeBack _) run
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some _), rfl, agreeBack _⟩

#print axioms tcp_find_in_flows_rows
#print axioms tcp_find_filed_rows
#print axioms tcp_flow_holds_rows
#print axioms tcp_file_rows
#print axioms tcp_take_predicted_state_ack_rows
#print axioms tcp_take_predicted_rows

end TcpLayerSameRows
