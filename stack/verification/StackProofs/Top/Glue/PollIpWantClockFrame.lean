import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import IpLayer.Lemmas.Send.Wrap4NoRoutes

/-! Exact native IP wait effects from the identification and PMTU fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP wait preserves the state or updates the two wake fields within the longest hold of
an identification. The actual header read determines the branch. -/
theorem ip_want_of_header_within
    {s : StackDriven.IpState R MB} {q : Whole.State} {mdl most : Nat}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (clockBound : s.host.now.val < U64.max)
    (identClock : IpLayerId4.TableAt s.host.ident4 s.host.now.val mdl most)
    (deadlineBound : s.host.ident4_wake.val ≤ s.host.now.val + most)
    (pmtu4 : Pmtu4Related (ipMem R MB) s.host q.aged q.pmtu4)
    (hHeader : ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o) :
    ∃ s', (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      (s' = s ∨ ∃ (wake deadline : U64), deadline.val ≤ s.host.now.val + most ∧
        s' = { s with host := { s.host with want_wake := wake, ident4_wake := deadline } }) := by
  obtain ⟨o, hhf⟩ := hHeader
  cases o with
  | Now _ | Never _ =>
    refine ⟨s, ?_, Or.inl rfl⟩
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want _ _ _ _ = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    rw [call_time_eq, bind_ok, hhf, bind_ok]
    simp
  | Later =>
    let state (ww deadline : U64) : StackDriven.IpState R MB :=
      { s with host := { s.host with want_wake := ww, ident4_wake := deadline } }
    let onTime (d : U64) := d.val ≤ s.host.now.val + most
    suffices ∃ ww deadline, onTime deadline ∧
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
          (ipMem R MB) s now rq = ok (state ww deadline) by
      obtain ⟨ww, deadline, bound, run⟩ := this
      exact ⟨state ww deadline, run, Or.inr ⟨ww, deadline, bound, rfl⟩⟩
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
    | V6 _ => exact retry s.host.ident4_wake deadlineBound
    | V4 src =>
      cases hd : rq.destination with
      | V6 _ => exact retry s.host.ident4_wake deadlineBound
      | V4 dst =>
        let dest := core.num.U32.from_be_bytes dst
        obtain ⟨o, wait⟩ := IpLayerId4.wait_total s.host.ident4
          ⟨core.num.U32.from_be_bytes src, dest, rq.protocol⟩ s.host.now
          (by simpa [U64.max_eq] using clockBound)
        unfold dest at wait; simp only [lift, bind_ok]; rw [wait]
        cases o with
        | none =>
          simp only [bind_ok, uncurry_apply_pair]
          exact finishOk s.host.ident4_wake deadlineBound
        | some wake =>
          obtain ⟨entries, cache, _⟩ := pmtu4
          have wakeBound : onTime wake :=
            IpLayerId4.wait_bound _ _ _ 0#u64 (by simpa [U64.max_eq] using clockBound)
              (identClock.widen (Nat.zero_le _) (Nat.le_refl _)) wait
          let choose (candidate : U64) :=
            if s.host.ident4_wake = 0#u64 then candidate
            else if candidate < s.host.ident4_wake then candidate else s.host.ident4_wake
          have chooseBound (candidate : U64) (le : candidate.val ≤ wake.val) :
              onTime (choose candidate) := by
            have cb : onTime candidate := le.trans wakeBound
            unfold choose; split_ifs <;> first | exact cb | exact deadlineBound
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

/-- `ip_want_of_header_within` for a host with one configured identification lifetime. -/
theorem ip_want_of_header
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (_ : s.host.config = c)
    (clockBound : s.host.now.val < U64.max)
    (identClock : IpLayerId4.TableAt s.host.ident4 s.host.now.val (hostOf c e4 e6 g4 g6).mdl)
    (deadlineBound : s.host.ident4_wake.val ≤ s.host.now.val + (hostOf c e4 e6 g4 g6).mdl)
    (pmtu4 : Pmtu4Related (ipMem R MB) s.host q.aged q.pmtu4)
    (hHeader : ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o) :
    ∃ s', (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      (s' = s ∨ ∃ (wake deadline : U64), deadline.val ≤ s.host.now.val + (hostOf c e4 e6 g4 g6).mdl ∧
        s' = { s with host := { s.host with want_wake := wake, ident4_wake := deadline } }) :=
  ip_want_of_header_within now rq clockBound identClock deadlineBound pmtu4 hHeader

#print axioms ip_want_of_header_within
#print axioms ip_want_of_header

end StackGlue.Poll
