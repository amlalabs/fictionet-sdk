import TcpLayer.Lemmas.NoHangs.Fixed.Answer
import TcpLayer.Lemmas.NoHangs.Fixed.Arrive
import TcpLayer.Lemmas.NoHangs.Fixed.Host
import TcpLayer.Lemmas.NoHangs.Fixed.Prepare
import TcpLayer.Lemmas.NoHangs.Fixed.Pull
import TcpLayer.Effect.RowKept.Output.ArmDeferredFirst
import LayerRfc.Restrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Tcp.HoldsRelease
import TcpLayer.Effect.Tcp.LayerWant
import TcpLayer.Effect.Tcp.LayerWrap
import TcpLayer.Effect.Tcp.TakesRefused
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.DeferredChosen

/-! # What every call keeps of TCP's host

Every call `MeetsRfc` makes of the TCP layer and of its host API but `deferred`, and the setting that
offers ECN, keeps the host (`HostKept`) from a related state: the rows are written only through `row_mut`, each row
written back kept (`Effect/RowKept`), or with its send room written, which keeps the buffer's length
(`send_room_write_spec`); and the owed arena only through `as_mut`, whose write-back keeps its length
(`SliceLawful`).

`deferred` puts a row or a reset off, so it does not keep `HostKept`. It and that setting keep the arena
counts (`deferred_fixed`, `call_fixed`), and with them every call does (`keeps_fixed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerSackInv (tablePlaces tablePlaces_some)
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope}
variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `deferred` keeps the arena counts, on every host. -/
theorem deferred_fixed (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64} (p : Fixed mem s₁ s)
    (e : (tcpTakes mem).LayerInst.deferred s now = ok s') : Fixed mem s₁ s' := by
  have e' := (TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans e
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
    p.kept (by rw [TcpLayerStepClock.stepped_eq]; exact (HostKept.refl s).of_frame (.refl _))
  generalize TcpLayerStepClock.stepped s now = s1 at e' p1
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq] at e'; subst e'; exact p1
  · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e'
    · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      rw [ok.injEq] at e'; subst e'; exact p1.of_owed rfl rfl rfl rfl
    · -- At the clock's ceiling the chosen reply is dropped.
      obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      rw [ok.injEq] at e'; subst e'
      exact (take_owed_fixed laws p1 h2).of_owed rfl rfl rfl rfl
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows ∧
        placeTicks mem t =
          placeTicks mem s1.rows ∧
        tablePlaces mem t = tablePlaces mem s1.rows := by
      cases o with
      | none =>
        try dsimp only at ht
        rw [ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; exact ⟨count_back laws hmut none rfl, ticks_none laws hmut, by rw [laws.rows.2.2.2 _ _ _ hmut]⟩
      | some c =>
        try dsimp only at ht
        obtain ⟨_, harm, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain ⟨_, wait, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain rfl := (TcpEffect.start_wait_effect _ _ _ _ _ _).mp wait
        obtain ⟨_, put, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        rw [TcpEffect.put_off_eq] at put
        obtain rfl := TcpLayerScoreboard.ok_inj put
        rw [ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]
        exact ⟨count_back laws hmut _ rfl, ticks_some laws hmut (by kept_facts; kept_close),
          tablePlaces_some laws hmut (by kept_facts; kept_close)⟩
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_owed hc.1 rfl hc.2.1 hc.2.2)

/-- Every call of the application that does not offer ECN keeps the host. -/
theorem call_kept {s s' : Tcp M Bf Rn Rw Ow} {l h now q x}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (e : (tcpHostApi mem).call s now q = ok (x, s'))
    (noEcn : ¬ OffersEcn q.1) (opens : Dials q.1 → scope.opens) : HostKept mem scope s s' := by
  obtain ⟨_, _, rows, _, _⟩ := rel.toRel.witness
  refine in_place_call_kept laws e noEcn opens (.refl _) fun i row read held => ?_
  obtain ⟨n, counted, _⟩ := rows.count_ok
  by_cases inside : i.val < n.val
  · exact (rows.slot_wf i row ⟨n, counted, inside, read⟩).send_wf
  · rw [laws.rows.2.2.1 s.rows n i counted (by omega)] at read
    cases Library.ok_inj read

/-- Every call of the application keeps the arena counts. -/
theorem call_fixed {s₁ s s' : Tcp M Bf Rn Rw Ow} {l h now q x}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (e : (tcpHostApi mem).call s now q = ok (x, s'))
    (p : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  by_cases ecn : OffersEcn q.1
  · obtain ⟨_, data⟩ := q
    obtain ⟨slot, rfl⟩ := ecn
    change TcpProtoSpec.HostCalls.inPlaceCall mem s now (.Set slot (.Ecn true), data) = ok (x, s') at e
    unfold TcpProtoSpec.HostCalls.inPlaceCall at e
    obtain ⟨⟨_, _⟩, run, e⟩ := Library.bind_ok_inv e
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj e
    rw [TcpEffect.Tcp.host_call_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    exact host_set_fixed laws run (p.kept (step_clock_kept clock (.refl _)))
  · exact p.kept (call_kept rel e ecn fun _ => trivial)

/-- The layers below take segments again: the host is kept. -/
theorem unblocked_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (e : (tcpTakes mem).LayerInst.unblocked s = ok s') : HostKept mem scope s s' := by
  have e := (TcpEffect.Tcp.layer_unblocked_eq mem s).symm.trans e
  split at e
  · exact clear_deferred_kept laws counted e (.refl _)
  · exact Library.ok_inj e ▸ .refl _

/-- **Every call keeps the arena counts.** -/
theorem keeps_fixed (s₁ : Tcp M Bf Rn Rw Ow) :
    Keeps (tcpTakes mem) (tcpHostApi mem)
      (fun s => ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (Fixed mem s₁) where
  arrive _ p e := p.kept (arrive_kept laws trivial e (Nat.zero_le _) (.refl _))
  refused {s _ now why} _ p e := by
    obtain rfl := Library.ok_inj ((TcpEffect.Tcp.takes_refused_eq mem s now why).symm.trans e)
    exact p
  call := fun ⟨_, _, rel⟩ p e => call_fixed rel e p
  pull rel p e :=
    let ⟨_, _, rel⟩ := rel
    let ⟨_, _, rows, _, _⟩ := rel.toRel.witness
    let ⟨_, counted, _⟩ := rows.count_ok
    p.kept (pull_kept laws counted (.refl _) e)
  header := by
    intro _ _ rq
    cases rq
  wrap {s _ now rq out _} _ p e := by
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj ((TcpEffect.Tcp.layer_wrap_eq mem s now rq out).symm.trans e)
    exact p
  want {s _ now rq} _ p e := by
    obtain rfl := Library.ok_inj ((TcpEffect.Tcp.layer_want_eq mem s now rq).symm.trans e)
    exact p
  prepare rel p e :=
    let ⟨_, _, rel⟩ := rel
    let ⟨_, _, rows, _, _⟩ := rel.toRel.witness
    let ⟨_, counted, _⟩ := rows.count_ok
    p.kept (prepare_kept laws counted e (Nat.zero_le _) (.refl _))
  emit _ p e := emit_keeps (K := Fixed mem _) (scope := .any) (fun kept p => p.kept kept) trivial laws
    (fun _ {_ _ _} take p => take_owed_fixed laws p take) p e
  unsent _ p e :=
    (unsent_keeps (K := Fixed mem _) (scope := .any) (fun kept p => p.kept kept) trivial laws
      (fun _ {_ _ _} take p => take_owed_fixed laws p take) p e).elim id
      fun ⟨_, _, _, run, kept⟩ => (deferred_fixed laws p ((TcpEffect.Tcp.layer_deferred_eq ..).trans run)).kept kept
  deferred _ p e := deferred_fixed laws p e
  unblocked := fun ⟨_, _, rel⟩ p e =>
    let ⟨_, _, rows, _, _⟩ := rel.toRel.witness
    let ⟨n, counted, _⟩ := rows.count_ok
    p.kept (unblocked_kept laws ⟨n, counted⟩ e)
  release {s _ now k} p e := by
    obtain rfl := Library.ok_inj ((TcpEffect.Tcp.holds_release_eq mem s now k).symm.trans e)
    exact p

end TcpLayerNoHangs
