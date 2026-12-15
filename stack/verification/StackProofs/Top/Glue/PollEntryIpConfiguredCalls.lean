import StackProofs.Top.Glue.PollEntryIpConfiguredPathCalls
import IpLayer.Top.Pads
import IpLayer.Lemmas.Expire
import StackProofs.Lemmas.HeadlineResolution
import LayerJoin.ChainOutput

/-! Complete configured IP ordinary call, pull, clock, wake, want, progress, padding,
retry, resolution, and `MeetsRfc` / `Answers` packaging proofs on `IpEvolvedRel`.

Zero frozen-route or empty-table assumptions: all ordinary per-operation laws (`call`,
`pull`, `unblocked`, `lower_progress`, `deferred_for`, `wake`, `want`, `PadsNothing`,
`JoinCalls`, `JoinResolution`, `take_failed_v6`, `outer_resolving`, and `MeetsRfc` /
`Answers` packaging over orthogonal arrival, header, and prepare/progress hooks) hold
across arbitrary post-commit `Stack.configure` states with live static routes, live
IPv4/IPv6 owed ICMP, and live IPv4/IPv6 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedOrdinaryLaws

variable {R MB : Usize}

/-- Complete `MeetsRfc.pull` clause on `IpEvolvedRel`: IP never pulls unsolicited
upper-layer items and returns `.Nothing` preserving state and history verbatim. -/
theorem ipEvolvedRel_pull_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (StackDriven.Prepare.ipTakes R MB).pull s now = ok (p, s') ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (StackDriven.Prepare.ipTakes R MB).refused s' now why = ok s'' ∧
          IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (StackEffect.Tx.ipMem R MB) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hmem => by cases hmem),
    (fun hrec => by simpa using hrec), (fun _ h => by cases h)⟩

/-- Complete `MeetsRfc.unblocked` clause on `IpEvolvedRel`. -/
theorem ipEvolvedRel_unblocked_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (StackDriven.Prepare.ipTakes R MB).LayerInst.unblocked s = ok s' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h :=
  ⟨_, IpEffect.ip_unblocked_effect (StackEffect.Tx.ipMem R MB) s,
    rel.with_retry core.num.U64.MAX none⟩

/-- `deferred_for` preserves `IpEvolvedRel` verbatim (no frozen `IpInv` needed). -/
theorem ipEvolvedRel_deferred_for
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {u u' : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {now : U64}
    (d : (StackDriven.Prepare.ipTakes R MB).LayerInst.deferred u now = ok u')
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor u' l h) (retry : layer.Retry) :
    ∃ v, (StackDriven.Prepare.ipTakes R MB).LayerInst.deferred_for u now retry = ok v ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor v l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨o, ho, -, -⟩ := front_spec (StackEffect.Tx.ipMem R MB) u'.host.icmp st.q.owed atSt.inv.owed
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (StackEffect.Tx.ipMem R MB) u now = ok u' at d
  change ∃ v, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (StackEffect.Tx.ipMem R MB) u now retry = ok v ∧ _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
  rw [d, bind_ok, ho, bind_ok]
  cases o with
  | none => exact ⟨u', rfl, c, e4, e6, r4, r6, st, atSt⟩
  | some unit =>
    exact ⟨_, rfl, (show IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor u' l h from
      ⟨c, e4, e6, r4, r6, st, atSt⟩).with_retry u'.deferred_at (some (unit.requested.next_hop, retry))⟩

/-- `lower_progress` preserves `IpEvolvedRel` verbatim. -/
theorem ipEvolvedRel_lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (StackDriven.Prepare.ipTakes R MB).LayerInst.lower_progress s = ok s' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rel⟩
  · exact ⟨_, cleared, rel.with_retry _ _⟩

/-- Every active reassembly slot's deadline is at least `s.reasm.earliest` (below `U64.max`),
directly on `IpEvolvedInv` (zero empty-route or legacy-address assumption). -/
theorem ipEvolvedInv_earliest_le_first_timeout
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∀ kr ∈ q.reasm,
      s.reasm.earliest.val ≤ kr.2.first + FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) kr.1 ∧
      s.reasm.earliest.val < U64.max := by
  intro kr hkr
  obtain ⟨rCfg, hTo, hReasm⟩ := hinv.reasm
  obtain ⟨ss, bs, hsl⟩ := hReasm.wf.memSlices
  obtain ⟨hearl, _, hqr_act⟩ := hReasm.matchSlices ss bs hsl.slots_ref hsl.memory_ref
  obtain ⟨i, hs⟩ := hqr_act kr.1 kr.2 hkr
  have hmem_take : (ss.val[i]'hs.lt_len) ∈ ss.val.take s.reasm.count.val := by
    have htl : i < (ss.val.take s.reasm.count.val).length := by
      have hcnt := hsl.count_le
      simp only [Slice.length] at hcnt
      have hlt := hs.lt_count
      rw [List.length_take]; omega
    have heq : (ss.val.take s.reasm.count.val)[i]'htl = ss.val[i]'hs.lt_len := List.getElem_take
    rw [← heq]; exact List.getElem_mem htl
  have hle := minWake_le_mem _ _ hmem_take hs.active
  have hdl := hs.slot_matches.deadlineEq
  have hwake : slotWake (ss.val[i]'hs.lt_len).deadline ≤ (ss.val[i]'hs.lt_len).deadline.val := by
    unfold slotWake; split_ifs <;> omega
  have hwake_lt : slotWake (ss.val[i]'hs.lt_len).deadline < U64.max := by
    unfold slotWake; split_ifs
    · have : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    · have : (ss.val[i]'hs.lt_len).deadline.val ≤ U64.max := by scalar_tac
      omega
  rw [hearl]
  have hfirst : (ss.val[i]'hs.lt_len).deadline.val ≤
      kr.2.first + FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) kr.1 := by
    rw [hdl, ← hTo]; exact Nat.min_le_right _ _
  exact ⟨by omega, by omega⟩

/-- Native `Ip.wake` on `IpEvolvedInv` returns `w` bounded above by `s.reasm.earliest`. -/
theorem ipEvolvedInv_wake_spec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ w : U64, WakePost (StackEffect.Tx.ipMem R MB) s q w := by
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
  obtain ⟨rCfg, _, hReasm⟩ := hinv.reasm
  obtain ⟨_, hiff, _⟩ := reasm_wake_spec (StackEffect.Tx.ipMem R MB) rCfg s.reasm q.reasm hReasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (StackEffect.Tx.ipMem R MB) s
    (let ⟨o, read, _⟩ := front_spec (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed hinv.owed; ⟨o, read⟩)
  have hnil_iff : q.owed = [] ↔ s.host.icmp.len.val = 0 := by
    rw [← hlen]; exact List.length_eq_zero_iff.symm
  have hmin : q.owed = [] →
      w.val = min (IpEffect.identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) :=
    fun h => hrun.quiet (hnil_iff.mp h)
  refine ⟨w, {
    wake_eq := hw_ok, effect := hrun
    owed_zero := fun h none hl => hrun.owed (fun hz => h (hnil_iff.mpr hz)) none hl
    owed_deferred := fun h none hl => hrun.deferred_le (fun hz => h (hnil_iff.mpr hz)) none hl
    want_zero := fun h0 => by
      have hw0 : s.host.want_wake.val = 0 := by rw [h0]; rfl
      have := hrun.bounded; rw [hw0] at this; omega
    le_earliest := hrun.le_earliest, min_eq := hmin
    earliest_eq := fun hnil hmax hidmax => by
      have hw := hmin hnil
      have h1 : s.host.want_wake.val = U64.max := by rw [hmax, hmax64]
      have hid : IpEffect.identificationWake s.host.ident4_wake = U64.max := by rw [hidmax]; rfl
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hwe : w = s.reasm.earliest := UScalar.eq_of_val_eq (by rw [hw, h1, hid]; omega)
      exact ⟨hwe, by rw [hwe]; exact hiff⟩
    max_idle := fun hnil hwmax => by
      have hw := hmin hnil; rw [hw] at hwmax
      have h1 : s.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      exact ⟨hiff.mpr (by omega), UScalar.eq_of_val_eq (by rw [hmax64]; omega)⟩ }⟩

/-- Complete `MeetsRfc.wake` clause on `IpEvolvedRel` (unconditional). -/
theorem ipEvolvedRel_wake_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (StackDriven.Prepare.ipTakes R MB).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨w, hwk⟩ := ipEvolvedInv_wake_spec atSt.inv
  refine ⟨w, hwk.wake_eq, fun hrec t hnot => ?_⟩
  obtain ⟨hlog, _⟩ := ipEvolved_not_overdue_of_recoverable atSt.runsInit
    (fun k r0 hm _ => atSt.inv.sound k r0 hm) (r.latest l) hrec
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hov : st.q.Overdue (st.hostConfig c₀ g4 g6) t := by
    by_contra hno
    exact hnot (ipEvolved_recoverable_of_not_overdue atSt.runsInit hlog atSt.inv.heldNone
      (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) t hno)
  obtain ⟨k, r0, hm, _, hlt⟩ := hov
  rw [atSt.hostConfig_eq] at hlt
  obtain ⟨hle, hlt_max⟩ := ipEvolvedInv_earliest_le_first_timeout atSt.inv (k, r0) hm
  dsimp only at hle
  have hwe := hwk.le_earliest
  exact ⟨fun h => by omega, by omega⟩

/-- Native `Ip.want` on `IpEvolvedInv` from `Host.header_for` totality, preserving
`IpEvolvedInv` and `host.now`. -/
theorem ipEvolvedInv_want_of_header
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hHeader : ∃ o, Host.header_for (StackEffect.Tx.ipMem R MB) s.host rq = ok o) :
    ∃ s', (StackDriven.Prepare.ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      s'.host.now = s.host.now ∧ IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q := by
  obtain ⟨o, hhf⟩ := hHeader
  cases o with
  | Now _ =>
    exact ⟨s, by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want _ _ _ _ = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      rw [call_time_eq, bind_ok, hhf, bind_ok]; simp, rfl, hinv⟩
  | Never _ =>
    exact ⟨s, by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want _ _ _ _ = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      rw [call_time_eq, bind_ok, hhf, bind_ok]; simp, rfl, hinv⟩
  | Later =>
    let state (ww deadline : U64) : StackDriven.IpState R MB :=
      { s with host := { s.host with want_wake := ww, ident4_wake := deadline } }
    let onTime (d : U64) := d.val ≤ s.host.now.val + (hostOf c e4 e6 g4 g6).mdl
    suffices ∃ ww deadline, onTime deadline ∧
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
          (StackEffect.Tx.ipMem R MB) s now rq = ok (state ww deadline) by
      obtain ⟨ww, deadline, bound, run⟩ := this
      exact ⟨state ww deadline, run, rfl, { hinv with
        pmax := hinv.pmax.frame rfl rfl rfl
        routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
        ident4Deadline := bound }⟩
    let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
    have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    let fallback (deadline : U64) : Result (StackDriven.IpState R MB) := do
      let cut ← core.num.U64.MAX - 1000#u64
      if eff < cut then let ww ← eff + 1000#u64; ok (state ww deadline)
      else ok (state 0#u64 deadline)
    have retry (deadline : U64) (bound : onTime deadline) :
        ∃ ww d, onTime d ∧ fallback deadline = ok (state ww d) := by
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1000#u64) (by decide))
      unfold fallback; simp only [hi, bind_ok]
      split
      · rename_i hlt
        have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
        have hi_val : i.val = U64.max - 1000 := by rw [hiv.1, hmax64]; rfl
        obtain ⟨i1, hi1, _⟩ := Library.ok_of_spec
          (U64.add_spec (x := eff) (y := 1000#u64) (by
            have hltv : eff.val < i.val := hlt; change eff.val + 1000 ≤ U64.max; omega))
        exact ⟨i1, deadline, bound, by rw [hi1, bind_ok]⟩
      · exact ⟨0#u64, deadline, bound, rfl⟩
    let finish (deadline : U64) :=
      if eff < deadline then ok (state s.host.want_wake deadline) else fallback deadline
    have finishOk (deadline : U64) (bound : onTime deadline) :
        ∃ ww d, onTime d ∧ finish deadline = ok (state ww d) := by
      unfold finish; split
      · exact ⟨s.host.want_wake, deadline, bound, rfl⟩
      · exact retry deadline bound
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    rw [call_time_eq, bind_ok, hhf, bind_ok]; simp only [bind_ok, ↓reduceIte]; rw [heff_ok, bind_ok]
    cases hs : rq.source with
    | V6 _ => exact retry s.host.ident4_wake hinv.ident4Deadline
    | V4 src =>
      cases hd : rq.destination with
      | V6 _ => exact retry s.host.ident4_wake hinv.ident4Deadline
      | V4 dst =>
        let dest := core.num.U32.from_be_bytes dst
        obtain ⟨o, wait⟩ := IpLayerId4.wait_total s.host.ident4
          ⟨core.num.U32.from_be_bytes src, dest, rq.protocol⟩ s.host.now
          (by simpa [U64.max_eq] using hinv.nowBelowMax)
        unfold dest at wait; simp only [lift, bind_ok]; rw [wait]
        cases o with
        | none =>
          simp only [bind_ok, uncurry_apply_pair]
          exact finishOk s.host.ident4_wake hinv.ident4Deadline
        | some wake =>
          obtain ⟨entries, cache, _⟩ := hinv.pmtu4
          obtain ⟨life, _, lifeVal⟩ := identification_lifetime_spec (StackEffect.Tx.ipMem R MB) s.host
          rw [hinv.cfgEq] at lifeVal; change life.val = (hostOf c e4 e6 g4 g6).mdl at lifeVal
          have wakeBound : onTime wake := by
            unfold onTime; rw [← lifeVal]
            exact IpLayerId4.wait_bound _ _ _ life (by simpa [U64.max_eq] using hinv.nowBelowMax)
              (by rw [lifeVal]; exact hinv.ident4Clock) wait
          let choose (candidate : U64) :=
            if s.host.ident4_wake = 0#u64 then candidate
            else if candidate < s.host.ident4_wake then candidate else s.host.ident4_wake
          have chooseBound (candidate : U64) (le : candidate.val ≤ wake.val) :
              onTime (choose candidate) := by
            have cb : onTime candidate := le.trans wakeBound
            unfold choose; split_ifs <;> first | exact cb | exact hinv.ident4Deadline
          have chooseOk (candidate : U64) :
              (if s.host.ident4_wake = 0#u64 then ok candidate
               else if candidate < s.host.ident4_wake then ok candidate else ok s.host.ident4_wake) =
                ok (choose candidate) := by unfold choose; split_ifs <;> rfl
          rcases capacities : s.host.path_mtu_entries with ⟨count, other⟩
          simp only [fictionet_interface_datagrams.DfMode.Insts.CoreCmpPartialEqDfMode.eq,
            bind_ok, uncurry_apply_pair]
          split
          · split
            · rename_i nonzero
              have positive : 0 < count.val := by
                by_contra! small
                have zero : count = 0#usize := UScalar.eq_of_val_eq (by change count.val = 0; omega)
                simp [zero] at nonzero
              obtain ⟨index, hash, bucket⟩ := IpLayerPmtu.bucket4_spec dest count positive
              have fits := cache.fits; rw [capacities] at fits
              have inArena : index.val < entries.length :=
                Nat.lt_of_lt_of_le (by rw [bucket]; exact Nat.mod_lt _ positive) fits
              obtain ⟨path, read, _⟩ := Library.ok_of_spec (Slice.index_usize_spec entries index inArena)
              rcases expiries : s.host.config.path_mtu_expiry_ms with ⟨expiry, _⟩
              simp only [dest] at hash
              let expires := core.num.U64.saturating_add path.set_at expiry
              have earlier : (if expires < wake then ok expires else ok wake) =
                  ok (if expires < wake then expires else wake) := by split <;> rfl
              unfold expires at earlier
              have hread : Array.Insts.CoreConvertAsRefSlice.as_ref s.host.pmtu4 = ok entries := cache.read
              simp only [hread, bind_ok, hash, read, earlier, uncurry_apply_pair,
                chooseOk, ← capacities]
              exact finishOk _ (chooseBound (if expires < wake then expires else wake) (by split <;> scalar_tac))
            · simp only [bind_ok, uncurry_apply_pair, chooseOk, ← capacities]
              exact finishOk _ (chooseBound wake le_rfl)
          · simp only [bind_ok, uncurry_apply_pair, chooseOk, ← capacities]
            exact finishOk _ (chooseBound wake le_rfl)

/-- Complete `MeetsRfc.want` clause on `IpEvolvedRel` from `Host.header_for` totality. -/
theorem ipEvolvedRel_want_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (headerTotal : ∀ {c e4 e6 r4 r6 s q} (rq : fictionet_interface_datagrams.IpSend U32 Unit),
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q →
      ∃ o, Host.header_for (StackEffect.Tx.ipMem R MB) s.host rq = ok o)
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (StackDriven.Prepare.ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨s', hwant, hnow', hinv'⟩ := ipEvolvedInv_want_of_header now rq atSt.inv (headerTotal rq atSt.inv)
  exact ⟨s', [], hwant, ⟨c, e4, e6, r4, r6, st, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := by simpa using atSt.runs, inv := hinv'
    v6_entries := atSt.v6_entries, kept := by simpa using atSt.kept
    now_eq := by rw [hnow']; simpa using atSt.now_eq
    aged := by rw [hnow']; exact atSt.aged }⟩,
    (fun _ hmem => by cases hmem), (fun hrec => by simpa using hrec)⟩

/-- `PadsNothing` (`ParametricJoinedBundle.p₂`) holds unconditionally for `IpEvolvedRel`. -/
theorem ipEvolvedRel_pads_nothing
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) :
    Machines.Calls.PadsNothing (StackDriven.Prepare.ipTakes R MB)
      (fun t => ∃ l h, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor t l h) := fun _ _ _ _ _ h =>
  IpLayerPads.pads_nothing (StackEffect.Tx.ipMem R MB) _ _ _ _ trivial h

/-- `JoinCalls` holds unconditionally for `IpEvolvedRel` over any lower layer whose
`want_retry` makes `want`'s change. -/
theorem ipEvolvedRel_joinCalls {L Rd : Type}
    {lower : layer.Layer L (fictionet_interface_packets.Frame U32) Rd
      fictionet_interface_datagrams.SendRefusal}
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (want : ∀ {l l' : L} {now : U64} {q : fictionet_interface_packets.Frame U32} {w : U64},
      lower.want l now q = ok l' → lower.wake l' = ok w → ∃ r, lower.want_retry l now q = ok (r, l')) :
    Machines.Calls.JoinCalls lower (StackDriven.Prepare.ipTakes R MB).LayerInst
      (fun u h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor u l h) where
  want := want
  defer := fun d ⟨l, r⟩ retry =>
    let ⟨v, e, r'⟩ := ipEvolvedRel_deferred_for d r retry; ⟨v, e, l, r'⟩
  progress := fun ⟨l, r⟩ =>
    let ⟨v, e, r'⟩ := ipEvolvedRel_lower_progress r; ⟨v, e, l, r'⟩

end EvolvedOrdinaryLaws

section ResolutionAndPackager

variable {R MB : Usize}

private theorem ipEvolvedRel_record_waiting_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {t : Nat}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l (h ++ [.deferred t])) (token : Nat) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l (h ++ [.waiting token, .deferred t]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  refine ⟨c, e4, e6, r4, r6, st, { atSt with kept := ⟨atSt.kept.allowed, ?_, ?_, ?_, ?_⟩ }⟩
  · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using atSt.kept.below
  · simpa [tookAbove_append, tookAbove] using atSt.kept.above
  · simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using atSt.kept.up
  · simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using atSt.kept.down

/-- `JoinResolution` (`ParametricJoinedBundle.resi`) between any Link relation with a
`resolving_v6` witness and `IpEvolvedRel` (works for Ethernet, DisabledV6, BareIp, and
evolved configured Link relations). -/
theorem ipEvolvedRel_link_ip_resolution
    {E₁ Q₁ A₁ : Type}
    {linkRel : StackDriven.LinkState → List E₁ → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₁ A₁
      fictionet_interface_datagrams.SendRefusal) → Prop}
    (linkResolving : ∀ {s l h} (request : fictionet_interface_packets.Frame U32),
      linkRel s l h → ∃ token next,
        StackHeadlineJoin.linkTakes.LayerInst.resolving_v6 s request = ok (token, next) ∧
        linkRel next l (h ++ token.toList.map fun t => Ev.resolving t.val))
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (okTime : U64 → Prop) :
    JoinResolution StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun s h => ∃ l, linkRel s l h)
      (fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, next, read, after⟩ := linkResolving request related
    exact ⟨token, next, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ deferred kept _ _ _
    obtain ⟨log, related⟩ := kept
    exact ⟨s, next, rfl, deferred, log, ipEvolvedRel_record_waiting_deferred related token.val⟩

/-- Outer-join `take_failed_v6` on `Chain Link Ip` with `IpEvolvedRel`. -/
theorem ipEvolvedRel_link_ip_take_failed
    {Lesson Q A : Type}
    (linkRel : StackDriven.LinkState → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (tells : layer.Told StackDriven.LinkState Lesson)
    (learns : layer.Learns (StackDriven.IpState R MB) Lesson) :
    let ipRel := fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h
    ∀ {s h}, ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel s h →
      ∃ token next,
        (chainT (StackDriven.Prepare.ipTakes R MB) StackHeadlineJoin.linkTakes tells learns).LayerInst.take_failed_v6 s =
          ok (token, next) ∧
        ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel next
          (h ++ token.toList.map fun t => Ev.failedUp t.val) :=
  fun related => chain_take_failed (tells := tells) (learns := learns)
    (fun ⟨l, ipRel⟩ => let ⟨tok, next, took, adv⟩ := ipRel.take_failed_v6; ⟨tok, next, took, l, adv⟩)
    related

/-- Outer-join `resolving_v6` on `Chain Link Ip` with `IpEvolvedRel`. -/
theorem ipEvolvedRel_link_ip_outer_resolving
    {Lesson Q A : Type}
    (linkRel : StackDriven.LinkState → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (tells : layer.Told StackDriven.LinkState Lesson)
    (learns : layer.Learns (StackDriven.IpState R MB) Lesson) :
    let ipRel := fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h
    ∀ {api bound backM backU sizeAbove sizeBelow okTime due accepts}
      (_ipLawful : Lawful (StackDriven.Prepare.ipTakes R MB) api bound backM backU ipRel sizeAbove sizeBelow okTime due accepts)
      (_inside : JoinResolution StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel okTime)
      {s h} (request : fictionet_interface_datagrams.IpSend U32 Unit),
      ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel s h →
      ∃ token next,
        (chainT (StackDriven.Prepare.ipTakes R MB) StackHeadlineJoin.linkTakes tells learns).LayerInst.resolving_v6 s request =
          ok (token, next) ∧
        ChainInv StackHeadlineJoin.linkTakes (StackDriven.Prepare.ipTakes R MB) linkRel ipRel next
          (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  intro ipRel api bound backM backU sizeAbove sizeBelow okTime due accepts ipLawful inside s h request related
  exact chain_resolving (tells := tells) (learns := learns) ipLawful inside.resolving
    (fun {ip _} _ related => ⟨none, ip, rfl, by simpa using related⟩) request related

/-- Orthogonal prepare/emit/unsent progress hooks for `MeetsRfc.progress`. -/
structure IpEvolvedProgressHooks
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) where
  rank : StackDriven.IpState R MB → Nat
  burst : StackDriven.IpState R MB → Nat
  prepare_rank_le : ∀ {s l h} (now : U64) s',
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s
  wake_progress : ∀ {s l h} (now : U64) s' s'' (w : U64),
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.prepare s now = ok (none, s') →
    (StackDriven.Prepare.ipTakes R MB).pull s' now = ok (.Nothing, s'') →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.wake s' = ok w → w.val ≠ U64.max →
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now < U64.max / 2 →
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now < w.val ∧
      ∃ o'' s3, (StackDriven.Prepare.ipTakes R MB).LayerInst.prepare s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨ (∃ x s4, (StackDriven.Prepare.ipTakes R MB).pull s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, (StackDriven.Prepare.ipTakes R MB).LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
            (StackDriven.Prepare.ipTakes R MB).pull s3 w = ok (.Nothing, s4)) ∨
          rank s3 < rank s')
  emit_burst_lt : ∀ {s l h} (now : U64) hd s' out s'' out',
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.prepare s now = ok (some hd, s') →
    out.length = hd.len.val →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.emit s' now out = ok (s'', out') →
    burst s'' < burst s
  unsent_burst_lt : ∀ {s l h} (now : U64) hd s' f s'',
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.prepare s now = ok (some hd, s') →
    (StackDriven.Prepare.ipTakes R MB).LayerInst.unsent s' now f = ok s'' → burst s'' < burst s

/-- Complete `MeetsRfc.progress` clause on `IpEvolvedRel`, discharging both `pull` clauses
unconditionally and forwarding the 4 prepare/wake/emit/unsent clauses from `hooks`. -/
theorem ipEvolvedRel_progress_of_hooks
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (hooks : IpEvolvedProgressHooks (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) :
    let m := StackDriven.Prepare.ipTakes R MB
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ (rank burst : StackDriven.IpState R MB → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' → burst s'' < burst s) := by
  refine ⟨hooks.rank, hooks.burst, ?_, ?_,
    hooks.prepare_rank_le, hooks.wake_progress, hooks.emit_burst_lt, hooks.unsent_burst_lt⟩
  · intro s l h now s' _ hp
    have hpull : (StackDriven.Prepare.ipTakes R MB).pull s now = ok (.Nothing, s) :=
      pull_spec (StackEffect.Tx.ipMem R MB) s now
    rw [hpull] at hp
    cases (Prod.mk.inj (Library.ok_inj hp)).1
  · intro s l h now s' _ hp
    have hpull : (StackDriven.Prepare.ipTakes R MB).pull s now = ok (.Nothing, s) :=
      pull_spec (StackEffect.Tx.ipMem R MB) s now
    rw [hpull] at hp
    rw [(Prod.mk.inj (Library.ok_inj hp)).2]

/-- Complete `MeetsRfc` (`ParametricJoinedBundle.m₂`) packager on `IpEvolvedRel`,
combining the unconditional `kept`/`call`/`pull`/`want`/`unblocked`/`wake`/`progress`
laws with orthogonal arrival, header, and prepare/progress hooks. -/
theorem ipEvolvedRel_meets_rfc
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (arriveHook : ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      let m := StackDriven.Prepare.ipTakes R MB
      let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
        ((∃ es,
          (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a)) ∧
          r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
            ∃ s'' es', m.refused s' now why = ok s'' ∧
              Rel s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
          r.controlOnly l (RfcFormIpReading.ipReading.below (Machines.Calls.downs h) (.record b)) ∧
          ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
            r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now))))
    (headerHook : ∀ {s l h} (rq : fictionet_interface_datagrams.IpSend U32 Unit),
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      let m := StackDriven.Prepare.ipTakes R MB
      let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ o s', m.LayerInst.header s rq = ok (o, s') ∧
        Rel s' l h ∧ m.LayerInst.header s' rq = ok (o, s') ∧
        (∀ hd, o = .Now hd →
          hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen ∧
          (∀ (now : U64) (out : Slice U8),
            hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
            ∃ s'' out' es, m.LayerInst.wrap s' now rq out = ok (s'', out') ∧
              out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
              (Machines.Calls.pad hd.least.val out'.val).length = hd.requested.bytes.val ∧
              Rel s'' (l ++ es)
                (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                       .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
              r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)) ∧
          ∀ f selected, ∃ g, Machines.Calls.headerRefusal m.LayerInst s' hd.len selected f = ok g ∧
            ∀ now : U64, ∃ es,
              Rel s' (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
              r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)) ∧
        (o = .Later → ∀ (now : U64) s'', m.LayerInst.want s' now rq = ok s'' →
          ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
            ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
          Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
            ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max) ∧
        (∀ f, o = .Never f → ∀ now : U64, ∃ es,
          Rel s' (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
          r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)))
    (headerTotal : ∀ {c e4 e6 r4 r6 s q} (rq : fictionet_interface_datagrams.IpSend U32 Unit),
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q →
      ∃ o, Host.header_for (StackEffect.Tx.ipMem R MB) s.host rq = ok o)
    (prepareHook : ∀ {s l h} (now : U64),
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      let m := StackDriven.Prepare.ipTakes R MB
      let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
        Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
        (∀ hd, o = some hd →
          hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.len.val = hd.requested.bytes.val ∧
          Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
              out'.length = hd.len.val ∧
              Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∀ f, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
            DeferredThen r RfcFormIpReading.ipReading Rel s'' (l ++ es) es' h hd.requested now ∧
            r.At (r.clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (o = none → Machines.Calls.OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
          ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
            (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
              ¬ r.Due (l ++ es) (r.clock l now)) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
              r.Recoverable (l ++ es) (r.latest (l ++ es)) →
                QuietEnd true m s' (r.Finished (l ++ es)))))
    (progressHooks : IpEvolvedProgressHooks (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) :
    MeetsRfc (StackDriven.Prepare.ipTakes R MB) (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB))
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true := by
  refine ⟨fun rel => rel.kept,
    fun now b rel => arriveHook now b rel,
    fun now q adm rel => ipEvolvedRel_call_spec now q rel adm,
    fun now rel => ipEvolvedRel_pull_spec now rel,
    fun rq rel => headerHook rq rel,
    fun now rq rel => ipEvolvedRel_want_spec headerTotal now rq rel,
    fun now rel => prepareHook now rel,
    fun rel => ipEvolvedRel_unblocked_spec rel,
    fun rel => ipEvolvedRel_wake_spec rel,
    ipEvolvedRel_progress_of_hooks progressHooks⟩

/-- Complete `Answers` packager from `ipEvolvedRel_meets_rfc`. -/
theorem ipEvolvedRel_answers
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (meets : MeetsRfc (StackDriven.Prepare.ipTakes R MB) (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB))
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true) :
    Machines.Calls.Answers (StackDriven.Prepare.ipTakes R MB) RfcFormIpReading.ipBackUp
      (fun s h => ∃ l, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (fun _ => True) (evidenceOk none) :=
  meets.answers

end ResolutionAndPackager

#print axioms ipEvolvedRel_pull_spec
#print axioms ipEvolvedRel_unblocked_spec
#print axioms ipEvolvedRel_deferred_for
#print axioms ipEvolvedRel_lower_progress
#print axioms ipEvolvedInv_earliest_le_first_timeout
#print axioms ipEvolvedInv_wake_spec
#print axioms ipEvolvedRel_wake_spec
#print axioms ipEvolvedInv_want_of_header
#print axioms ipEvolvedRel_want_spec
#print axioms ipEvolvedRel_pads_nothing
#print axioms ipEvolvedRel_joinCalls
#print axioms ipEvolvedRel_link_ip_resolution
#print axioms ipEvolvedRel_link_ip_take_failed
#print axioms ipEvolvedRel_link_ip_outer_resolving
#print axioms ipEvolvedRel_progress_of_hooks
#print axioms ipEvolvedRel_meets_rfc
#print axioms ipEvolvedRel_answers

end StackGlue.Poll
