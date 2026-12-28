import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersTickShared
open TcpLayerTopRecoverable (extendLast)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickBridges

open TcpLayerTopTimersTickCloseR2Rfc (r2_measures_snoc deferredRtoOrigin_snoc_metadata
  r2_cond_snoc_metadata r2_cond_snoc_negAdv)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

def finReached (a : Agreed) (p : List Event) : Bool :=
  match ourFinSeq p with
  | none => false
  | some f => decide (1 ≤ ((sndState a p).nxt - f).toNat ∧ ((sndState a p).nxt - f).toNat ≤ 1073725442)

theorem snd_prefix_invariants {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} (p : List Event)
    (hevs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hmaxWnd : (sndState a p).maxWnd ≤ 1073725440) :
    ((sndState a p).iss.isSome = true →
      ((sndState a p).nxt - (sndState a p).una).toNat ≤
        1073725441 + (if finReached a p then 1 else 0)) ∧
    (∀ h ∈ sentOctets a p,
      (sndState a p).iss.isSome = true ∧
      1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
      lt32 (sndState a p).una h.keepUntil = true ∧
      le32 h.keepUntil (sndState a p).nxt = true) := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [sndState, withPrefix, withPrefixAux, SndState.init],
      fun h hh => by simp [sentOctets, withPrefix, withPrefixAux] at hh⟩
  | append_singleton xs e ih =>
    have hevs_xs : ∀ pe ∈ withPrefix xs, EventOk net (cfgOf secret) a pe :=
      fun pe hpe => hevs pe (by rw [withPrefix_snoc_local]; exact List.mem_append_left _ hpe)
    have hev_last : EventOk net (cfgOf secret) a (xs, e) :=
      hevs (xs, e) (by rw [withPrefix_snoc_local]; exact List.mem_append_right _ List.mem_cons_self)
    have hmw_xs : (sndState a xs).maxWnd ≤ 1073725440 :=
      le_trans (sndState_maxWnd_mono a xs e) hmaxWnd
    obtain ⟨ih_bnd, ih_oct⟩ := ih hevs_xs hmw_xs
    have hsnd_step : sndState a (xs ++ [e]) = sndStep a (sndState a xs) (xs, e) := by
      unfold sndState; rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hoct_step : sentOctets a (xs ++ [e]) =
        match e with
        | .sent t =>
          if t.seg.header.flags.rst || keepAliveForm (sndState a xs) t.seg then sentOctets a xs else
          let inside := match peerAckWindow a xs with
            | none => false
            | some (ak, w) => (List.range t.seg.data.length).all
                (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))
          (List.range t.seg.data.length).foldl (fun hs i =>
            let y := t.seg.firstDataSeq + UInt32.ofNat i
            let e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            if hs.any (fun h => h.seq == y) then
              hs.map (fun h => if h.seq == y then
                { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e0 then e0 else h.keepUntil }
                else h)
            else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                          count := 1, originalInWindow := inside, keepUntil := e0 }]) (sentOctets a xs)
        | .received _ =>
          let before := sndState a xs
          let after := sndState a (xs ++ [e])
          if lt32 before.una after.una then
            (sentOctets a xs).filter (fun h => !le32 h.keepUntil after.una)
          else sentOctets a xs
        | _ => sentOctets a xs := by
      unfold sentOctets
      rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    cases e with
    | received r =>
      have hfin_eq : ourFinSeq (xs ++ [.received r]) = ourFinSeq xs := by
        unfold ourFinSeq txs; rw [List.filterMap_append]; simp [Event.tx?]
      have hnxt_eq : (sndState a (xs ++ [.received r])).nxt = (sndState a xs).nxt := by
        rw [hsnd_step]; unfold sndStep; dsimp only
        by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && (sndState a xs).iss.isSome) = true
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && (sndState a xs).iss.isSome && (sndState a xs).wnd.isNone) = true <;> simp [h2]
      have hfr_eq : finReached a (xs ++ [.received r]) = finReached a xs := by
        unfold finReached; rw [hfin_eq, hnxt_eq]
      set st := sndState a xs
      rw [hfr_eq, hsnd_step, hoct_step]
      unfold sndStep; dsimp only
      by_cases hcond : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [st, hcond, ↓reduceIte]
        have hiss_xs : st.iss.isSome = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.2
        have hb0 := ih_bnd hiss_xs
        by_cases hadv : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true
        · simp only [st, hadv, ↓reduceIte]
          have hlt_ak : lt32 st.una r.seg.header.ack = true := (Bool.and_eq_true _ _).mp hadv |>.1
          have hle_ak : le32 r.seg.header.ack st.nxt = true := (Bool.and_eq_true _ _).mp hadv |>.2
          rw [lt32_iff] at hlt_ak; rw [le32_iff] at hle_ak
          have hb0_2 : (st.nxt - st.una).toNat ≤ 1073725442 := by
            cases hfr : finReached a xs <;> rw [hfr] at hb0 <;> simp at hb0 <;> omega
          have hchain := u32_sub_chain st.una r.seg.header.ack st.nxt
          have hnew_le : (st.nxt - r.seg.header.ack).toNat < (st.nxt - st.una).toNat := by omega
          have hlt_after : lt32 (sndState a xs).una (sndState a (xs ++ [.received r])).una = true := by
            rw [hsnd_step]; unfold sndStep; simp [st, hcond, hadv, lt32_iff, hlt_ak]
          have huna_after : (sndState a (xs ++ [.received r])).una = r.seg.header.ack := by
            rw [hsnd_step]; unfold sndStep; simp [st, hcond, hadv]
          refine ⟨fun _ => ?_, fun h hh => ?_⟩
          · change (st.nxt - r.seg.header.ack).toNat ≤
              1073725441 + (if finReached a xs then 1 else 0)
            exact Nat.le_trans (Nat.le_of_lt hnew_le) hb0
          rw [hlt_after, huna_after] at hh
          simp only [↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hh
          obtain ⟨hmem, hnotle⟩ := hh
          obtain ⟨_, hk1, hk2, hult, hkle⟩ := ih_oct h hmem
          refine ⟨hiss_xs, hk1, hk2, ?_, hkle⟩
          rw [lt32_iff] at hult ⊢; rw [le32_iff] at hkle
          have hnot_le_nat : ¬ (r.seg.header.ack - h.keepUntil).toNat < 2147483648 := by
            intro hc; exact absurd ((le32_iff h.keepUntil r.seg.header.ack).mpr hc) (by rw [hnotle]; decide)
          have hch1 := u32_sub_chain st.una h.keepUntil st.nxt
          have hch2 := u32_sub_chain r.seg.header.ack h.keepUntil st.nxt
          have hrev := u32_sub_val h.keepUntil r.seg.header.ack
          have hrev2 := u32_sub_val r.seg.header.ack h.keepUntil
          have ha_lt := h.keepUntil.toNat_lt; have hb_lt := r.seg.header.ack.toNat_lt
          omega
        · simp only [st, hadv, Bool.false_eq_true, ↓reduceIte]
          have hlt_f : lt32 (sndState a xs).una (sndState a (xs ++ [.received r])).una = false := by
            rw [hsnd_step]; unfold sndStep
            simp only [st, hcond, hadv, Bool.false_eq_true, ↓reduceIte]
            cases hlt0 : lt32 st.una st.una with
            | false => rfl
            | true => rw [lt32_iff] at hlt0; simp at hlt0
          simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ih_bnd, ih_oct⟩
      · simp only [st, hcond, Bool.false_eq_true, ↓reduceIte]
        have hlt_f : lt32 (sndState a xs).una (sndState a (xs ++ [.received r])).una = false := by
          rw [hsnd_step]; unfold sndStep
          simp only [st, hcond, Bool.false_eq_true, ↓reduceIte]
          have hlt_self : lt32 st.una st.una = false := by
            cases hlt0 : lt32 st.una st.una with
            | false => rfl
            | true => rw [lt32_iff] at hlt0; simp at hlt0
          split_ifs <;> exact hlt_self
        simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && (sndState a xs).iss.isSome && (sndState a xs).wnd.isNone) = true <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true] <;> exact ⟨ih_bnd, ih_oct⟩
    | sent t =>
      set st := sndState a xs
      have henc : Encodes net t.seg t.bytes := hev_last.2.2.2.2.2.2.1
      have hsr : SendRules net (cfgOf secret) a xs t := hev_last.2.2.2.2.2.2.2.1
      have hdlen_le : t.seg.data.length ≤ 65535 := encodes_data_len_le henc
      have hseglen_le : t.seg.segLen ≤ 65537 := by
        unfold Segment.segLen; cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;> simp <;> omega
      have hfin_snoc : ourFinSeq (xs ++ [.sent t]) =
          match ourFinSeq xs with
          | some f => some f
          | none => if t.seg.header.flags.fin && !t.seg.header.flags.rst then some (finSeqOf t.seg) else none := by
        unfold ourFinSeq txs; rw [List.filterMap_append, List.find?_append]
        cases hfind : (xs.filterMap Event.tx?).find? (fun x => x.seg.header.flags.fin && !x.seg.header.flags.rst) with
        | some ev => simp
        | none =>
          simp only [Option.none_or, List.filterMap_cons, List.filterMap_nil, Event.tx?, List.find?_cons]
          cases t.seg.header.flags.fin <;> cases t.seg.header.flags.rst <;> simp
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · have hfin_eq : ourFinSeq (xs ++ [.sent t]) = ourFinSeq xs := by
          rw [hfin_snoc]
          rcases (Bool.or_eq_true _ _).mp hskip with hrst | hka
          · cases ourFinSeq xs <;> simp [hrst]
          · have hnf : t.seg.header.flags.fin = false := by
              unfold keepAliveForm at hka; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hka; exact hka.1.1.1.1.2
            cases ourFinSeq xs <;> simp [hnf]
        have hst_eq : sndState a (xs ++ [.sent t]) = st := by
          rw [hsnd_step]; unfold sndStep; simp [st, hskip]
        have hfr_eq : finReached a (xs ++ [.sent t]) = finReached a xs := by
          unfold finReached; rw [hfin_eq, hst_eq]
        rw [hfr_eq, hst_eq, hoct_step]; simp only [st, hskip, ↓reduceIte]
        exact ⟨ih_bnd, ih_oct⟩
      · have hrst_f : t.seg.header.flags.rst = false := by
          cases hr : t.seg.header.flags.rst with
          | false => rfl
          | true => exact absurd (by simp [hr]) hskip
        have hka_f : keepAliveForm st t.seg = false := by
          cases hk : keepAliveForm st t.seg with
          | false => rfl
          | true => exact absurd (by simp [hk]) hskip
        have hka_f' : keepAliveForm (sndState a xs) t.seg = false := hka_f
        have hsso := hsr.1; unfold SendSequenceOk at hsso
        simp only [hka_f', Bool.false_eq_true, ↓reduceIte] at hsso
        have hsso' := hsso hrst_f
        have hdwo : DataWindowOk a xs t.seg :=
          TcpProtoSpec.SendStream.send_rules_data_window hsr
        simp only [DataWindowOk, hka_f', Bool.false_eq_true, ↓reduceIte] at hdwo
        have hdwo' := (hdwo hrst_f).1
        -- General `sentOctets` fold preservation (handles retransmits whose `e0 ≤ una` cleanly!).
        have hfold_ok : ∀ (una' nxt' : UInt32) (iss_ok : Bool),
            iss_ok = true →
            ((nxt' - una').toNat ≤ 1073725442) →
            (∀ h ∈ sentOctets a xs,
              1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true) →
            (0 < t.seg.data.length →
              le32 (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length) nxt' = true) →
            (∀ i < t.seg.data.length,
              sentBefore a xs (t.seg.firstDataSeq + UInt32.ofNat i) = false →
              lt32 una' (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length) = true) →
            ∀ h ∈ (List.range t.seg.data.length).foldl (fun hs i =>
              let y := t.seg.firstDataSeq + UInt32.ofNat i
              let e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
              if hs.any (fun h => h.seq == y) then
                hs.map (fun h => if h.seq == y then
                  { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e0 then e0 else h.keepUntil }
                  else h)
              else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                            count := 1, originalInWindow := (match peerAckWindow a xs with
                              | none => false
                              | some (ak, w) => (List.range t.seg.data.length).all
                                  (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))),
                            keepUntil := e0 }]) (sentOctets a xs),
              iss_ok = true ∧
              1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true := by
          intro una' nxt' iss_ok hiss_ok hb_un hinit he0_le hnew_lt
          suffices ∀ (idxs : List Nat) (hs : List SentOctet),
              (∀ i ∈ idxs, i < t.seg.data.length) →
              (∀ y, sentBefore a xs y = true → hs.any (fun h => h.seq == y) = true) →
              (∀ h ∈ hs, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true) →
              ∀ h ∈ idxs.foldl (fun hs i =>
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                let e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
                if hs.any (fun h => h.seq == y) then
                  hs.map (fun h => if h.seq == y then
                    { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e0 then e0 else h.keepUntil }
                    else h)
                else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                              count := 1, originalInWindow := (match peerAckWindow a xs with
                                | none => false
                                | some (ak, w) => (List.range t.seg.data.length).all
                                    (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))),
                              keepUntil := e0 }]) hs,
                1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true by
            intro h hh
            exact ⟨hiss_ok, this (List.range t.seg.data.length) (sentOctets a xs)
              (fun i hi => List.mem_range.mp hi) (fun _ hsb => hsb) hinit h hh⟩
          intro idxs
          induction idxs with
          | nil => intro hs _ _ hinv; exact hinv
          | cons i rest ihr =>
            intro hs hlt hsup hinv
            have hi : i < t.seg.data.length := hlt i List.mem_cons_self
            set e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            have he0_le' : le32 e0 nxt' = true := he0_le (by omega)
            have hdiff_y : (e0 - (t.seg.firstDataSeq + UInt32.ofNat i)).toNat = t.seg.data.length - i := by
              dsimp only [e0]
              have := u32_sub_val (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length)
                (t.seg.firstDataSeq + UInt32.ofNat i)
              have := u32_add_val t.seg.firstDataSeq (UInt32.ofNat t.seg.data.length)
              have := u32_add_val t.seg.firstDataSeq (UInt32.ofNat i)
              have dataFits : t.seg.data.length < 4294967296 := by omega
              have indexFits : i < 4294967296 := by omega
              have h4 : (UInt32.ofNat t.seg.data.length).toNat = t.seg.data.length := by
                exact UInt32.toNat_ofNat_of_lt' dataFits
              have h5 : (UInt32.ofNat i).toNat = i := by
                exact UInt32.toNat_ofNat_of_lt' indexFits
              have hf := t.seg.firstDataSeq.toNat_lt; omega
            apply ihr _ (fun j hj => hlt j (List.mem_cons_of_mem i hj))
            · intro y0 hsb0
              have hmem0 := List.any_eq_true.mp (hsup y0 hsb0)
              obtain ⟨h0, hh0, hseq0⟩ := hmem0
              dsimp only
              split
              · exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨h0, hh0, rfl⟩, by split <;> exact hseq0⟩
              · exact List.any_eq_true.mpr ⟨h0, List.mem_append_left _ hh0, hseq0⟩
            · intro h hh
              dsimp only at hh
              by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
              · simp only [hany, ↓reduceIte] at hh
                obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
                obtain ⟨k1, k2, k3, k4⟩ := hinv h0 hh0
                split
                · rename_i heq
                  have hseq_eq : h0.seq = t.seg.firstDataSeq + UInt32.ofNat i := beq_iff_eq.mp heq
                  by_cases hlt_ku : lt32 h0.keepUntil e0 = true
                  · simp only [hlt_ku, ↓reduceIte]
                    refine ⟨by rw [hseq_eq, hdiff_y]; omega,
                      by rw [hseq_eq, hdiff_y]; omega, ?_, he0_le'⟩
                    rw [lt32_iff] at k3 hlt_ku ⊢; rw [le32_iff] at k4 he0_le'
                    have hch1 := u32_sub_chain una' h0.keepUntil nxt'
                    have hch2 := u32_sub_chain h0.keepUntil e0 nxt'
                    have hch3 := u32_sub_chain una' h0.keepUntil e0
                    omega
                  · simp only [hlt_ku, Bool.false_eq_true, ↓reduceIte]; exact ⟨k1, k2, k3, k4⟩
                · exact ⟨k1, k2, k3, k4⟩
              · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hh
                rcases hh with hh0 | rfl
                · exact hinv h hh0
                · have hsb_f : sentBefore a xs (t.seg.firstDataSeq + UInt32.ofNat i) = false := by
                    cases hsb : sentBefore a xs (t.seg.firstDataSeq + UInt32.ofNat i) with
                    | false => rfl
                    | true => exact absurd (hsup _ hsb) hany
                  exact ⟨by dsimp only; rw [hdiff_y]; omega, by dsimp only; rw [hdiff_y]; omega,
                    hnew_lt i hi hsb_f, he0_le'⟩
        cases hiss : st.iss with
        | none =>
          by_cases hsyn : t.seg.isSyn = true
          · have hst' : sndState a (xs ++ [.sent t]) =
                { st with
                  iss := some t.seg.header.seq,
                  nxt := t.seg.header.seq + UInt32.ofNat t.seg.segLen,
                  una := t.seg.header.seq,
                  maxWnd := (sndState a (xs ++ [.sent t])).maxWnd } := by
              rw [hsnd_step]; unfold sndStep; simp [st, hskip, hiss, hsyn]
            have hfsyn : t.seg.header.flags.syn = true := by
              exact hsyn
            have hnfin : t.seg.header.flags.fin = false := hsso'.1 hfsyn
            have hseglen_eq : t.seg.segLen = t.seg.data.length + 1 := by
              unfold Segment.segLen; simp [hfsyn, hnfin]
            have hnxt_sub : ((t.seg.header.seq + UInt32.ofNat t.seg.segLen) - t.seg.header.seq).toNat = t.seg.segLen :=
              u32_add_sub_cancel t.seg.header.seq t.seg.segLen (by omega)
            have hno_oct : sentOctets a xs = [] := by
              cases ho : sentOctets a xs with
              | nil => rfl
              | cons h0 _ =>
                have h1 := (ih_oct h0 (by rw [ho]; exact List.mem_cons_self)).1
                rw [hiss] at h1; cases h1
            have he0_eq : t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length =
                t.seg.header.seq + UInt32.ofNat t.seg.segLen := by
              simp only [Segment.firstDataSeq, hfsyn, ↓reduceIte, hseglen_eq,
                UInt32.ofNat_add, UInt32.ofNat_one]
              rw [UInt32.add_assoc, UInt32.add_comm (1 : UInt32) (UInt32.ofNat t.seg.data.length)]
            rw [hst', hoct_step]
            simp only [hrst_f, hka_f', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun _ => by rw [hnxt_sub]; omega, ?_⟩
            apply hfold_ok t.seg.header.seq (t.seg.header.seq + UInt32.ofNat t.seg.segLen) true rfl
              (by rw [hnxt_sub]; omega)
              (fun h hh => by rw [hno_oct] at hh; cases hh)
              (fun _ => by rw [he0_eq]; exact (le32_iff _ _).mpr (by simp))
              (fun _ _ _ => by rw [he0_eq]; exact (lt32_iff _ _).mpr ⟨by rw [hnxt_sub]; omega, by rw [hnxt_sub]; omega⟩)
          · have hst' : sndState a (xs ++ [.sent t]) = st := by
              rw [hsnd_step]; unfold sndStep; simp [st, hskip, hiss, hsyn]
            have hfsyn_f : t.seg.header.flags.syn = false := by
              cases hf : t.seg.header.flags.syn with
              | false => rfl
              | true => exact absurd (by unfold Segment.isSyn; simp [hf, hrst_f]) hsyn
            have hdata_nil : t.seg.data.length = 0 := by
              by_contra hne
              have hd := hdwo' 0 (by omega)
              have noIss := TcpProtoSpec.SendStream.noIss_inv xs hevs_xs hiss
              have hpaw : peerAckWindow a xs = none := by
                unfold peerAckWindow
                rw [noIss.wnd]
                rfl
              rw [hpaw] at hd; rw [hfsyn_f] at hd; cases hd
            rw [hst', hoct_step]
            simp only [hrst_f, hka_f', Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              hdata_nil, List.range_zero, List.foldl_nil]
            constructor
            · intro impossible
              change st.iss.isSome = true at impossible
              rw [hiss] at impossible
              cases impossible
            · exact ih_oct
        | some i0 =>
          have hiss_xs : st.iss.isSome = true := by simp [hiss]
          have hb0 := ih_bnd hiss_xs
          have oldDistance : (st.nxt - st.una).toNat ≤ 1073725442 := by
            have allowance : (if finReached a xs then 1 else 0) ≤ 1 := by
              split <;> omega
            omega
          set e := t.seg.header.seq + UInt32.ofNat t.seg.segLen
          set nxt' := if lt32 st.nxt e then e else st.nxt
          have hst' : sndState a (xs ++ [.sent t]) = { st with nxt := nxt' } := by
            rw [hsnd_step]; unfold sndStep; simp [st, hskip, hiss, nxt', e]
          have hfr_stay : nxt' = st.nxt → (if finReached a xs then 1 else 0) ≤
              (if finReached a (xs ++ [.sent t]) then 1 else 0) := by
            intro hstay
            unfold finReached
            rw [hfin_snoc, hst', hstay]
            cases ourFinSeq xs <;> simp [st]
          have hb_new : (nxt' - st.una).toNat ≤
              1073725441 + (if finReached a (xs ++ [.sent t]) then 1 else 0) := by
            by_cases hlt : lt32 st.nxt e = true
            · have hnxt'_eq : nxt' = e := by simp [nxt', hlt]
              rw [hnxt'_eq]
              by_cases hfsyn : t.seg.header.flags.syn = true
              · have hseq_eq : t.seg.header.seq = i0 := hsr.2.2.2.1 hfsyn i0 hiss
                have hnsa : st.synAcked = false := by
                  by_cases hack : t.seg.header.flags.ack = true
                  · exact (hsr.2.2.2.2.2.1 hfsyn hack).2.1
                  · have hack_f : t.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
                    have hph := hsr.2.2.2.2.1 hfsyn hack_f
                    cases hsa : st.synAcked with
                    | false => rfl
                    | true =>
                      exfalso
                      have hps := sndState_synAcked_imp_peerSyn xs hevs_xs hsa
                      have hest : established a xs = true := by unfold established; simp [hps, st, hsa]
                      unfold phase at hph; simp [hest] at hph
                have huna_eq : st.una = i0 :=
                  Option.some.inj ((sndState_synAcked_una_iss a xs hiss_xs hnsa).symm.trans hiss)
                rw [huna_eq]; dsimp only [e]; rw [hseq_eq, u32_add_sub_cancel i0 t.seg.segLen (by omega)]; omega
              · have hfsyn_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hfsyn
                have hle_seq : le32 t.seg.header.seq st.nxt = true := (hsr.2.2.2.2.2.2.1 hfsyn_f hrst_f).2.2.1
                by_cases hdnil : t.seg.data.length = 0
                · by_cases hfin : t.seg.header.flags.fin = true
                  · have hseglen1 : t.seg.segLen = 1 := by unfold Segment.segLen; simp [hfsyn_f, hfin, hdnil]
                    have he1 : e = t.seg.header.seq + 1 := by dsimp only [e]; rw [hseglen1]; rfl
                    rw [lt32_iff] at hlt; rw [le32_iff] at hle_seq
                    have hch := u32_sub_chain t.seg.header.seq st.nxt e
                    have hesub : (e - t.seg.header.seq).toNat = 1 := by rw [he1]; exact u32_add_sub_cancel _ 1 (by omega)
                    have hseq_nxt : t.seg.header.seq = st.nxt := by
                      have h0 : (st.nxt - t.seg.header.seq).toNat = 0 := by omega
                      have zero : st.nxt - t.seg.header.seq = 0 := UInt32.toNat_inj.mp h0
                      have same : st.nxt = t.seg.header.seq := by
                        simpa using UInt32.sub_eq_iff_eq_add.mp zero
                      exact same.symm
                    have hfs : finSeqOf t.seg = st.nxt := by
                      simp [finSeqOf, hseglen1, hseq_nxt]
                    have hfr_before : finReached a xs = false := by
                      unfold finReached
                      cases hf : ourFinSeq xs with
                      | none => rfl
                      | some f =>
                        have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                        rw [← hfeq, hfs]; simp [st]
                    have hfr_after : finReached a (xs ++ [.sent t]) = true := by
                      unfold finReached; rw [hfin_snoc, hst', hnxt'_eq]
                      have hsub1 : (e - st.nxt).toNat = 1 := by rw [he1, hseq_nxt]; exact u32_add_sub_cancel _ 1 (by omega)
                      cases hf : ourFinSeq xs with
                      | none => simp [hfin, hrst_f, hfs, hsub1]
                      | some f =>
                        have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                        simp [← hfeq, hfs, hsub1]
                    have he_nxt1 : (e - st.una).toNat = (st.nxt - st.una).toNat + 1 := by
                      have hch2 := u32_sub_chain st.una st.nxt e
                      have hes : (e - st.nxt).toNat = 1 := by rw [he1, hseq_nxt]; exact u32_add_sub_cancel _ 1 (by omega)
                      have allowance : (if finReached a xs then 1 else 0) ≤ 1 := by
                        split <;> omega
                      have fits : (st.nxt - st.una).toNat + 1 < 4294967296 := by omega
                      simpa only [hes, Nat.mod_eq_of_lt fits] using hch2
                    rw [hfr_before] at hb0; rw [hfr_after]
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb0; simp only [↓reduceIte]; omega
                  · have hfin_f : t.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hfin
                    have hseglen0 : t.seg.segLen = 0 := by unfold Segment.segLen; simp [hfsyn_f, hfin_f, hdnil]
                    have he0 : e = t.seg.header.seq := by dsimp only [e]; rw [hseglen0]; simp
                    rw [he0, lt32_iff] at hlt; rw [le32_iff] at hle_seq
                    have h1 := u32_sub_val t.seg.header.seq st.nxt
                    have h2 := u32_sub_val st.nxt t.seg.header.seq
                    have ha := t.seg.header.seq.toNat_lt; have hb := st.nxt.toNat_lt; omega
                · have hpos : 0 < t.seg.data.length := Nat.pos_of_ne_zero hdnil
                  set y := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
                  have hd := hdwo' (t.seg.data.length - 1) (by omega)
                  have hpaw : ∃ w, peerAckWindow a xs = some (st.una, w) ∧ w ≤ 1073725440 := by
                    cases hp : peerAckWindow a xs with
                    | none => rw [hp] at hd; rw [hfsyn_f] at hd; cases hd
                    | some aw =>
                      rcases aw with ⟨ak, w⟩
                      unfold peerAckWindow at hp
                      cases hw : st.wnd with
                      | none => rw [hw] at hp; cases hp
                      | some wnd =>
                        rcases wnd with ⟨wl1, wl2, ww⟩
                        rw [hw] at hp
                        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                        obtain ⟨rfl, rfl⟩ := hp
                        exact ⟨ww, rfl, le_trans (sndState_wnd_le_maxWnd a xs wl1 wl2 ww hw) hmw_xs⟩
                  obtain ⟨w, hpaw, hw_le⟩ := hpaw
                  rw [hpaw] at hd
                  change (y - st.una).toNat < w ∨
                    (w = 0 ∧ (y - st.una).toNat = 0 ∧ _) ∨ _ at hd
                  have he_from_y : (e - y).toNat = 1 + (if t.seg.header.flags.fin then 1 else 0) := by
                    have advance : e = y + UInt32.ofNat
                        (1 + if t.seg.header.flags.fin then 1 else 0) := by
                      dsimp only [e, y]
                      simp only [Segment.firstDataSeq, Segment.segLen, hfsyn_f,
                        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                      rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                      congr 2
                      omega
                    rw [advance]
                    exact u32_add_sub_cancel y _ (by cases t.seg.header.flags.fin <;> decide)
                  have increment : (e - y).toNat ≤ 2 := by
                    rw [he_from_y]
                    split <;> omega
                  have hfr_if_fin : t.seg.header.flags.fin = true → finReached a (xs ++ [.sent t]) = true := by
                    intro hfin
                    have he_fin1 : (e - finSeqOf t.seg).toNat = 1 := by
                      have positive : 0 < t.seg.segLen := by unfold Segment.segLen; omega
                      have advance : e = finSeqOf t.seg + UInt32.ofNat 1 := by
                        dsimp only [e]
                        unfold finSeqOf
                        rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                        congr 2
                        omega
                      rw [advance]
                      exact u32_add_sub_cancel _ 1 (by decide)
                    unfold finReached; rw [hfin_snoc, hst', hnxt'_eq]
                    cases hf : ourFinSeq xs with
                    | none => simp [hfin, hrst_f, he_fin1]
                    | some f =>
                      have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                      simp [← hfeq, he_fin1]
                  rcases hd with h1 | ⟨h2a, h2b, _⟩ | ⟨hsb, _, _⟩
                  · have hch := u32_sub_chain st.una y e
                    by_cases hfin : t.seg.header.flags.fin = true
                    · rw [hfr_if_fin hfin]; simp only [hfin, ↓reduceIte] at he_from_y ⊢; omega
                    · simp only [hfin, Bool.false_eq_true, ↓reduceIte] at he_from_y; omega
                  · have hch := u32_sub_chain st.una y e; omega
                  · unfold sentBefore at hsb
                    obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hsb
                    have hseq_eq : h0.seq = y := beq_iff_eq.mp hseq0
                    obtain ⟨_, hk1, hk2, hult, hkle⟩ := ih_oct h0 hh0
                    change lt32 st.una h0.keepUntil = true at hult
                    change le32 h0.keepUntil st.nxt = true at hkle
                    rw [lt32_iff] at hult hlt; rw [le32_iff] at hkle
                    have hch_yh := u32_sub_chain h0.seq h0.keepUntil st.nxt
                    have hch_uh := u32_sub_chain st.una h0.keepUntil st.nxt
                    have hnxt_y : 1 ≤ (st.nxt - y).toNat ∧ (st.nxt - y).toNat ≤ 1073725442 + 65535 := by
                      rw [← hseq_eq]; omega
                    have hch_ye := u32_sub_chain y st.nxt e
                    by_cases hfin : t.seg.header.flags.fin = true
                    · simp only [hfin, ↓reduceIte] at he_from_y
                      have hny1 : (st.nxt - y).toNat = 1 := by omega
                      have hen1 : (e - st.nxt).toNat = 1 := by omega
                      have hfin_eq_nxt : finSeqOf t.seg = st.nxt := by
                        have hfs : finSeqOf t.seg = y + 1 := by
                          dsimp only [y]
                          simp only [finSeqOf, Segment.firstDataSeq, Segment.segLen,
                            hfsyn_f, hfin, Bool.false_eq_true, ↓reduceIte,
                            Nat.add_zero, Nat.add_sub_cancel]
                          rw [UInt32.add_assoc]
                          change t.seg.header.seq + UInt32.ofNat t.seg.data.length =
                            t.seg.header.seq + (UInt32.ofNat (t.seg.data.length - 1) + UInt32.ofNat 1)
                          rw [← UInt32.ofNat_add]
                          congr 2
                          omega
                        rw [hfs]
                        have distance : st.nxt - y = (1 : UInt32) := UInt32.toNat_inj.mp hny1
                        have same : st.nxt = 1 + y := UInt32.sub_eq_iff_eq_add.mp distance
                        exact (same.trans (UInt32.add_comm _ _)).symm
                      have hfr_before : finReached a xs = false := by
                        unfold finReached
                        cases hf : ourFinSeq xs with
                        | none => rfl
                        | some f =>
                          have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                          rw [← hfeq, hfin_eq_nxt]; simp [st]
                      have hch_ue := u32_sub_chain st.una st.nxt e
                      have fits : (st.nxt - st.una).toNat + 1 < 4294967296 := by omega
                      have nextDistance : (e - st.una).toNat = (st.nxt - st.una).toNat + 1 := by
                        simpa only [hen1, Nat.mod_eq_of_lt fits] using hch_ue
                      rw [hfr_before] at hb0; rw [hfr_if_fin hfin]
                      simp only [Bool.false_eq_true, ↓reduceIte] at hb0; simp only [↓reduceIte]; omega
                    · simp only [hfin, Bool.false_eq_true, ↓reduceIte] at he_from_y; omega
            · have hnxt'_eq : nxt' = st.nxt := by simp [nxt', hlt]
              have := hfr_stay hnxt'_eq
              rw [hnxt'_eq]; omega
          have hb_new_2 : (nxt' - st.una).toNat ≤ 1073725442 := by
            have allowance : (if finReached a (xs ++ [.sent t]) then 1 else 0) ≤ 1 := by
              split <;> omega
            omega
          have hle_nxt' : ∀ x : UInt32, lt32 st.una x = true → le32 x st.nxt = true → le32 x nxt' = true := by
            intro x hux hxn
            dsimp only [nxt']
            by_cases hlt : lt32 st.nxt e = true
            · simp only [hlt, ↓reduceIte]
              have hbe : (e - st.una).toNat ≤ 1073725442 := by
                simpa only [nxt', hlt, ↓reduceIte] using hb_new_2
              rw [lt32_iff] at hux hlt; rw [le32_iff] at hxn ⊢
              have hch1 := u32_sub_chain st.una x st.nxt
              have hch2 := u32_sub_chain st.una st.nxt e
              have hch3 := u32_sub_chain x st.nxt e
              omega
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hxn
          rw [hst', hoct_step]
          simp only [hrst_f, hka_f', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ => hb_new, ?_⟩
          apply hfold_ok st.una nxt' st.iss.isSome hiss_xs hb_new_2
            (fun h hh => by
              obtain ⟨_, k1, k2, k3, k4⟩ := ih_oct h hh
              exact ⟨k1, k2, k3, hle_nxt' h.keepUntil k3 k4⟩)
          · -- `he0_le : 0 < data.length → le32 e0 nxt' = true`
            intro hpos
            set e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            have he_ge_e0 : (e - e0).toNat = if t.seg.header.flags.fin then 1 else 0 := by
              have start : t.seg.firstDataSeq = t.seg.header.seq +
                  UInt32.ofNat (if t.seg.header.flags.syn then 1 else 0) := by
                cases hs : t.seg.header.flags.syn <;> simp [Segment.firstDataSeq, hs]
              have advance : e = e0 + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) := by
                dsimp only [e, e0]
                rw [start, UInt32.add_assoc, UInt32.add_assoc,
                  ← UInt32.ofNat_add, ← UInt32.ofNat_add]
                congr 2
                unfold Segment.segLen
                omega
              rw [advance]
              exact u32_add_sub_cancel _ _ (by cases t.seg.header.flags.fin <;> decide)
            have endIncrement : (e - e0).toNat ≤ 1 := by
              rw [he_ge_e0]
              split <;> omega
            dsimp only [nxt']
            by_cases hlt : lt32 st.nxt e = true
            · simp only [hlt, ↓reduceIte, le32_iff]; omega
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
              -- `¬ lt32 st.nxt e`: prove `le32 e0 st.nxt` using `DataWindowOk` on `y = firstDataSeq + (data.length - 1)`!
              set y := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
              have he0_y : (e0 - y).toNat = 1 := by
                have advance : e0 = y + UInt32.ofNat 1 := by
                  dsimp only [e0, y]
                  rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                  congr 2
                  omega
                rw [advance]
                exact u32_add_sub_cancel _ 1 (by decide)
              have hle_of_lt_una :
                  (0 < (e0 - st.una).toNat ∧ (e0 - st.una).toNat ≤ 1073790977) →
                  le32 e0 st.nxt = true := by
                intro ⟨positiveEnd, boundedEnd⟩
                have hnot_lt : ¬ (0 < (e - st.nxt).toNat ∧ (e - st.nxt).toNat < 2147483648) :=
                  fun hc => hlt ((lt32_iff st.nxt e).mpr hc)
                rw [le32_iff]
                have hch1 := u32_sub_chain st.una e0 e
                have hch2 := u32_sub_chain st.una st.nxt e
                have hch3 := u32_sub_chain e0 st.nxt e
                have hrev := u32_sub_val st.nxt e0
                have hrev2 := u32_sub_val e0 st.nxt
                have forwardBound := (e - st.nxt).toNat_lt
                have reverseBound := (st.nxt - e0).toNat_lt
                have ha := st.nxt.toNat_lt; have hb := e0.toNat_lt; omega
              have hd := hdwo' (t.seg.data.length - 1) (by omega)
              cases hp : peerAckWindow a xs with
              | none =>
                rw [hp] at hd
                have hseq_eq : t.seg.header.seq = i0 := hsr.2.2.2.1 hd i0 hiss
                have hnsa : st.synAcked = false := by
                  by_cases hack : t.seg.header.flags.ack = true
                  · exact (hsr.2.2.2.2.2.1 hd hack).2.1
                  · have hack_f : t.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
                    have hph := hsr.2.2.2.2.1 hd hack_f
                    cases hsa : st.synAcked with
                    | false => rfl
                    | true =>
                      exfalso
                      have hps := sndState_synAcked_imp_peerSyn xs hevs_xs hsa
                      have hest : established a xs = true := by unfold established; simp [hps, st, hsa]
                      unfold phase at hph; simp [hest] at hph
                have huna_eq : st.una = i0 := Option.some.inj ((sndState_synAcked_una_iss a xs hiss_xs hnsa).symm.trans hiss)
                apply hle_of_lt_una
                rw [huna_eq]
                have he0_sub : (e0 - i0).toNat = 1 + t.seg.data.length := by
                  have advance : e0 = i0 + UInt32.ofNat (1 + t.seg.data.length) := by
                    dsimp only [e0]
                    simp only [Segment.firstDataSeq, hd, ↓reduceIte, hseq_eq]
                    rw [UInt32.add_assoc, UInt32.ofNat_add, UInt32.ofNat_one]
                  rw [advance]
                  exact u32_add_sub_cancel _ _ (by omega)
                omega
              | some aw =>
                rcases aw with ⟨ak, w⟩
                have hak_w : ak = st.una ∧ w ≤ 1073725440 := by
                  unfold peerAckWindow at hp
                  cases hw : st.wnd with
                  | none => rw [hw] at hp; cases hp
                  | some wnd =>
                    rcases wnd with ⟨wl1, wl2, ww⟩
                    rw [hw] at hp
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                    obtain ⟨rfl, rfl⟩ := hp
                    exact ⟨rfl, le_trans (sndState_wnd_le_maxWnd a xs wl1 wl2 ww hw) hmw_xs⟩
                obtain ⟨rfl, hw_le⟩ := hak_w
                rw [hp] at hd
                change (y - st.una).toNat < w ∨
                  (w = 0 ∧ (y - st.una).toNat = 0 ∧ _) ∨ _ at hd
                rcases hd with h1 | ⟨h2a, h2b, _⟩ | ⟨hsb, _, _⟩
                · apply hle_of_lt_una; have hch := u32_sub_chain st.una y e0; omega
                · apply hle_of_lt_una; have hch := u32_sub_chain st.una y e0; omega
                · unfold sentBefore at hsb
                  obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hsb
                  have hseq_eq : h0.seq = y := beq_iff_eq.mp hseq0
                  obtain ⟨_, hk1, hk2, hult, hkle⟩ := ih_oct h0 hh0
                  change lt32 st.una h0.keepUntil = true at hult
                  change le32 h0.keepUntil st.nxt = true at hkle
                  rw [lt32_iff] at hult; rw [le32_iff] at hkle ⊢
                  have hch1 := u32_sub_chain h0.seq h0.keepUntil st.nxt
                  have hch2 := u32_sub_chain st.una h0.keepUntil st.nxt
                  have hch3 := u32_sub_chain y e0 st.nxt
                  rw [hseq_eq] at hch1 hk1 hk2
                  have firstFits : (h0.keepUntil - st.una).toNat +
                      (st.nxt - h0.keepUntil).toNat < 4294967296 := by omega
                  rw [Nat.mod_eq_of_lt firstFits] at hch2
                  have secondFits : (h0.keepUntil - y).toNat +
                      (st.nxt - h0.keepUntil).toNat < 4294967296 := by omega
                  rw [Nat.mod_eq_of_lt secondFits] at hch1
                  have endpointBound := (st.nxt - e0).toNat_lt
                  omega
          · -- Every newly sent byte is ahead of UNA through this output.
            intro i hi hsb_f
            set y := t.seg.firstDataSeq + UInt32.ofNat i
            set e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            have he0_y : (e0 - y).toNat = t.seg.data.length - i := by
              have advance : e0 = y + UInt32.ofNat (t.seg.data.length - i) := by
                dsimp only [e0, y]
                rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                congr 2
                omega
              rw [advance]
              exact u32_add_sub_cancel _ _ (by omega)
            have hd := hdwo' i hi
            cases hp : peerAckWindow a xs with
            | none =>
              rw [hp] at hd
              have hseq_eq : t.seg.header.seq = i0 := hsr.2.2.2.1 hd i0 hiss
              have hnsa : st.synAcked = false := by
                by_cases hack : t.seg.header.flags.ack = true
                · exact (hsr.2.2.2.2.2.1 hd hack).2.1
                · have hack_f : t.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
                  have hph := hsr.2.2.2.2.1 hd hack_f
                  cases hsa : st.synAcked with
                  | false => rfl
                  | true =>
                    exfalso
                    have hps := sndState_synAcked_imp_peerSyn xs hevs_xs hsa
                    have hest : established a xs = true := by unfold established; simp [hps, st, hsa]
                    unfold phase at hph; simp [hest] at hph
              have huna_eq : st.una = i0 := Option.some.inj ((sndState_synAcked_una_iss a xs hiss_xs hnsa).symm.trans hiss)
              rw [huna_eq, lt32_iff]
              have he0_sub : (e0 - i0).toNat = 1 + t.seg.data.length := by
                have advance : e0 = i0 + UInt32.ofNat (1 + t.seg.data.length) := by
                  dsimp only [e0]
                  simp only [Segment.firstDataSeq, hd, ↓reduceIte, hseq_eq]
                  rw [UInt32.add_assoc, UInt32.ofNat_add, UInt32.ofNat_one]
                rw [advance]
                exact u32_add_sub_cancel _ _ (by omega)
              omega
            | some aw =>
              rcases aw with ⟨ak, w⟩
              have hak_w : ak = st.una ∧ w ≤ 1073725440 := by
                unfold peerAckWindow at hp
                cases hw : st.wnd with
                | none => rw [hw] at hp; cases hp
                | some wnd =>
                  rcases wnd with ⟨wl1, wl2, ww⟩
                  rw [hw] at hp
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                  obtain ⟨rfl, rfl⟩ := hp
                  exact ⟨rfl, le_trans (sndState_wnd_le_maxWnd a xs wl1 wl2 ww hw) hmw_xs⟩
              obtain ⟨rfl, hw_le⟩ := hak_w
              rw [hp] at hd
              change (y - st.una).toNat < w ∨
                (w = 0 ∧ (y - st.una).toNat = 0 ∧ _) ∨ _ at hd
              rcases hd with h1 | ⟨h2a, h2b, _⟩ | ⟨hsb, _, _⟩
              · rw [lt32_iff]; have hch := u32_sub_chain st.una y e0; omega
              · rw [lt32_iff]; have hch := u32_sub_chain st.una y e0; omega
              · rw [hsb_f] at hsb; cases hsb
    | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ | closed _ _ =>
      have previous := ih hevs_xs hmw_xs
      simp_rw [finReached, Bool.decide_and] at previous
      rw [hoct_step]
      convert previous using 1 <;>
        simp [finReached, ourFinSeq, txs, sndState, withPrefix_snoc_local,
          List.foldl_append, sndStep, Event.tx?, Bool.decide_and]
      all_goals rfl

end TcpLayerTopTimersTickBridges
