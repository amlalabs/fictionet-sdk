import TcpLayer.Lemmas.Cookie.NoRebuilt
import LayerTcpAcceptance.Top

/-! # Examples: an ACK to a closed port is never left unanswered

`closed_ack_not_finished`: a log of `rfc/tcp`'s host form whose only input
from below is the worked ACK to a closed port (`ackDg`), with nothing from
above, nothing down, and every event at time 0, is not finished: the spec
owes a reset for it. The whole-layer checks refute a layer that drops the ACK
with it (`LayerTcpAcceptance/ReleaseMutants.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-- What the layer's reading takes from below for the worked ACK. -/
def closedAckBelow : TcpProtoSpec.HostCalls.CallsBelow fictionet_interface_datagrams.IcmpMessage :=
  TcpProtoSpec.HostCalls.CallsBelow.host
    (TcpProtoSpec.HostForm.Below.segment (.v4 0xC0000201#32) (.v4 0xC6336402#32)
      { bytes := List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val,
        facts := { segment := (), broadcastDestination := false, sourceValid := true,
                   more := false, ce := false, returnRoute := none, sourceUnspecified := false },
        ip := { localAddress := .v4 0xC6336402#32, ipOptions := [], diffserv := 0 } })

theorem closed_ack_not_finished {Secret : Type} {cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : TcpProtoSpec.EndpointConfig}
    {settled : Nat → Nat → Prop}
    (l : List (TcpProtoSpec.HostCalls.CallsEv fictionet_interface_datagrams.IcmpMessage))
    (hdown_nil : l.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [])
    (hab_nil : l.flatMap TcpProtoSpec.HostCalls.CallsEv.above = [])
    (hbel_one : l.flatMap TcpProtoSpec.HostCalls.CallsEv.below = [closedAckBelow])
    (hat : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm
      cfg none settled).At 0 l)
    (hfin : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm
      cfg none settled).Finished l) : False := by
  unfold closedAckBelow at hbel_one
  obtain ⟨pre, e, post, hsplit, hfe, hpre_bel, -⟩ := flatMap_singleton_exists hbel_one
  obtain ⟨⟨cs, hreads, -⟩, hq0, -⟩ := hfin
  have hnodrop : ∀ e ∈ l, ∀ t, e ≠ .droppedReply t := by
    rintro e he t rfl
    have hceil := TcpProtoSpec.HostCalls.owedFrom_droppedReply_at_ceiling hq0 he
    have h0 : t = 0 := hat _ he t rfl
    omega
  obtain ⟨-, hno_owe⟩ := owedFrom_ge_len TcpProtoSpec.HostCalls.OwedState.empty l hdown_nil hnodrop TcpProtoSpec.HostCalls.OwedState.empty hq0
  have he_mem : e ∈ l := by rw [hsplit]; simp
  have he_not_owe := hno_owe e he_mem
  cases e with
  | closedOwe _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
  | listenOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
  | cookieOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
  | connRstOwe _ _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
  | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
    simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
  | flushAbort _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | sendReply _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | unsentReply _ _ _ _ _ reason => cases reason <;>
      simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostCalls.IpRefusal.below] at hfe
  | sendConnReply _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | unsentConnReply _ _ _ _ _ reason => cases reason <;> simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostCalls.IpRefusal.below] at hfe
  | unsentSeg _ _ _ _ reason _ => cases reason <;> simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostCalls.IpRefusal.below] at hfe
  | pathLimited _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | deferred _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | queueReport _ _ _ | release _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | negativeAdvice _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | pullReport _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | unmatchedIcmp _ _ | resolution _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | unmatchedPath _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | hostRefused _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | localSetting _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | clockTick _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | upperRefusal _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | droppedReply _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
  | host hev =>
    have htl : TcpProtoSpec.HostCalls.toHostLog l =
        TcpProtoSpec.HostCalls.toHostLog pre ++ hev :: TcpProtoSpec.HostCalls.toHostLog post := by
      rw [hsplit, TcpProtoSpec.HostCalls.toHostLog_append]; rfl
    have hidx : (TcpProtoSpec.HostCalls.toHostLog l)[(TcpProtoSpec.HostCalls.toHostLog pre).length]? = some hev := by
      rw [htl, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hevok := hreads.2.1 (TcpProtoSpec.HostCalls.toHostLog pre).length hev hidx
    have htake : (TcpProtoSpec.HostCalls.toHostLog l).take (TcpProtoSpec.HostCalls.toHostLog pre).length =
        TcpProtoSpec.HostCalls.toHostLog pre := by
      rw [htl, List.take_left]
    rw [htake] at hevok
    cases hev with
    | refused _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below] at hfe
    | cookie _ _ _ _ => simp [TcpProtoSpec.HostForm.EvOk] at hevok
    | cookieHeld _ _ => simp [TcpProtoSpec.HostForm.EvOk] at hevok
    | dropped _ a why =>
      simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
        TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
      obtain ⟨-, -, hs⟩ := hfe
      cases why with
      | mappedSyn =>
        obtain ⟨-, ⟨net, -, hacc⟩, hsyn, -⟩ := hevok
        have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val) := by
          rw [hs] at hacc; exact hacc.2.2.2.2.2.1
        have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.syn = false := by
          decide +kernel
        rw [hhdr, sl_val, hsyn_f] at hsyn
        cases hsyn
    | discarded _ src dst s err =>
      simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
        TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
      obtain ⟨rfl, rfl, rfl⟩ := hfe
      obtain ⟨-, net, hnet, hdrop⟩ := hevok
      simp only [TcpProtoSpec.HostForm.network, Option.some.injEq] at hnet
      subst hnet
      unfold TcpProtoSpec.Received at hdrop
      cases err with
      | tooShort => simp [TcpProtoSpec.HasError, TcpProtoSpec.fixedHeaderLen, sl, closedAckBytes] at hdrop
      | tooLong => simp [TcpProtoSpec.HasError, TcpProtoSpec.maxSegmentLen, sl, closedAckBytes] at hdrop
      | dataOffsetTooSmall => revert hdrop; simp [TcpProtoSpec.HasError, sl, closedAckBytes]; decide +kernel
      | dataOffsetBeyondSegment => revert hdrop; simp [TcpProtoSpec.HasError, sl, closedAckBytes]; decide +kernel
      | badChecksum => revert hdrop; simp [TcpProtoSpec.HasError, sl, closedAckBytes]; decide +kernel
      | illegalOptionLength k =>
        have hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea
            (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)) = .ok [] := by
          decide +kernel
        have h6 := hdrop.2.2.2.2.2
        rw [sl_val, hpo] at h6
        cases h6
      | nonZeroPadding =>
        have hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea
            (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)) = .ok [] := by
          decide +kernel
        have h6 := hdrop.2.2.2.2.2
        rw [sl_val, hpo] at h6
        cases h6
    | ignored _ a =>
      simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
        TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
      obtain ⟨-, -, hs⟩ := hfe
      obtain ⟨-, ⟨net, -, hacc⟩, hdisp⟩ := hevok
      have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val) := by
        rw [hs] at hacc; exact hacc.2.2.2.2.2.1
      have hds : TcpProtoSpec.Lookup.discardsIngress a.arrival = true := hdisp
      simp only [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast,
        TcpProtoSpec.discardsSyn, TcpProtoSpec.HostForm.Arriving.arrival, hhdr, hs, sl_val] at hds
      have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.syn = false := by
        decide +kernel
      rw [hsyn_f] at hds
      simp at hds
    | closed _ a reply =>
      simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
        TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
      obtain ⟨-, -, hs⟩ := hfe
      have hrep_none : reply = none := by
        have hd_e := flatMap_nil_elem hdown_nil _ he_mem
        cases reply with
        | none => rfl
        | some r => simp [TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down] at hd_e
      subst hrep_none
      obtain ⟨-, ⟨net, -, hacc⟩, -, hdisp⟩ := hevok
      have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val) := by
        rw [hs] at hacc; exact hacc.2.2.2.2.2.1
      have hcl : TcpProtoSpec.ClosedOk a.arrival none := hdisp.2.2
      simp only [TcpProtoSpec.ClosedOk, TcpProtoSpec.discardsSyn, TcpProtoSpec.discardsBroadcast,
        TcpProtoSpec.HostForm.Arriving.arrival, hhdr, hs, sl_val] at hcl
      have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.syn = false := by
        decide +kernel
      have hrst_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.rst = false := by
        decide +kernel
      rw [hsyn_f, hrst_f] at hcl
      simp at hcl
    | listen _ nm a reply =>
      obtain ⟨-, -, -, _, -, hholds, -⟩ := hevok
      have hawaits : TcpProtoSpec.HostForm.awaitsAt nm (TcpProtoSpec.HostCalls.toHostLog pre) = none := by
        unfold TcpProtoSpec.HostForm.awaitsAt
        rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
        intro x hx
        have hmem_pre := subLog_mem nm (TcpProtoSpec.HostCalls.toHostLog pre) x hx
        have hmem_all : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l := by
          rw [htl]; exact List.mem_append_left _ hmem_pre
        have hab_all : (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.above = [] :=
          toHostLog_above_nil l hab_nil
        have ha := flatMap_nil_elem hab_all _ hmem_all
        simp only [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
          List.map_eq_nil_iff] at ha
        cases hxev : x.ev with
        | entry ent =>
          cases ent with
          | user _ uc => cases uc <;> simp [hxev, TcpProtoSpec.Ev.above] at ha ⊢
          | _ => simp [TcpProtoSpec.Ev.isOpen]
        | _ => simp [TcpProtoSpec.Ev.isOpen]
      have hlis0 := stateOf_none_listening (cs nm)
        (TcpProtoSpec.HostForm.subLog nm (TcpProtoSpec.HostCalls.toHostLog pre)).length
      unfold TcpProtoSpec.HostForm.Holds TcpProtoSpec.HostForm.recordAt at hholds
      rw [hawaits, hlis0] at hholds
      cases hholds
    | conn nm x =>
      have hpre_ab : pre.flatMap TcpProtoSpec.HostCalls.CallsEv.above = [] := by
        rw [hsplit, List.flatMap_append, List.append_eq_nil_iff] at hab_nil; exact hab_nil.1
      have hpre_dn : pre.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [] := by
        rw [hsplit, List.flatMap_append, List.append_eq_nil_iff] at hdown_nil; exact hdown_nil.1
      have hpre_no_owe : ∀ z ∈ pre,
          (∀ t a r bs, z ≠ .closedOwe t a r bs) ∧ (∀ t nm a r bs, z ≠ .listenOwe t nm a r bs) ∧
          (∀ t nm p x m tx mr, z ≠ .connRstOwe t nm p x m tx mr) ∧
          (∀ t nm p tx mr, z ≠ .abortOwe t nm p tx mr) ∧
          (∀ t nm p tx mr, z ≠ .keepAliveAbortOwe t nm p tx mr) ∧
          (∀ t a diffserv r bs, z ≠ .cookieOwe t a diffserv r bs) := by
        intro z hz
        have hm := hno_owe z (by rw [hsplit]; exact List.mem_append_left _ hz)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t a r bs h; subst h; simp at hm
        · intro t nm a r bs h; subst h; simp at hm
        · intro t nm p x m tx mr h; subst h; simp at hm
        · intro t nm p tx mr h; subst h; simp at hm
        · intro t nm p tx mr h; subst h; simp at hm
        · intro t a diffserv r bs h; subst h; simp at hm
      have hab_pre := toHostLog_above_nil pre hpre_ab
      have hbel_pre := toHostLog_below_nil pre hpre_bel
      have hdown_pre := toHostLog_down_nil pre hpre_dn hpre_no_owe
      have hnm_mem : nm ∈ TcpProtoSpec.HostForm.names (TcpProtoSpec.HostCalls.toHostLog l) := by
        rw [htl]
        have hna : ∀ l1 l2 : List (TcpProtoSpec.HostForm.HostEv fictionet_interface_datagrams.IcmpMessage),
            TcpProtoSpec.HostForm.names (l1 ++ l2) = TcpProtoSpec.HostForm.names l1 ++ TcpProtoSpec.HostForm.names l2 := by
          intro l1 l2; induction l1 with
          | nil => rfl
          | cons y ys ihy => cases y <;> simp [TcpProtoSpec.HostForm.names, ihy]
        rw [hna]
        simp [TcpProtoSpec.HostForm.names]
      have hrr := hreads.1 nm hnm_mem
      rw [htl] at hrr
      have hrec_empty : TcpProtoSpec.HostForm.recordAt cs (TcpProtoSpec.HostCalls.toHostLog pre) nm = ⟨[], []⟩ :=
        prefix_record_empty (TcpProtoSpec.HostCalls.toHostLog pre)
          (.conn nm x :: TcpProtoSpec.HostCalls.toHostLog post) cs nm hrr hab_pre hbel_pre hdown_pre
          (fun y hy en => TcpLayerCookie.not_rebuilt_of_reads hreads
            (by rw [htl, subLog_append]; exact List.mem_append_left _ hy) en)
      cases hxev : x.ev with
      | entry ent =>
        cases ent with
        | received r m =>
          cases hxp : x.pair <;>
            simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
              TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
              TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] at hfe hevok
          obtain ⟨w, -, hholds, -⟩ := hevok
          cases w <;> simp [TcpProtoSpec.HostForm.Holds, hrec_empty] at hholds
        | wire we =>
          cases we <;>
            simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
              TcpProtoSpec.HostCalls.hostBelowToCalls, TcpProtoSpec.HostForm.Tagged.below,
              TcpProtoSpec.Ev.below] at hfe
        | _ =>
          simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
            TcpProtoSpec.HostCalls.hostBelowToCalls, TcpProtoSpec.HostForm.Tagged.below,
            TcpProtoSpec.Ev.below] at hfe
      | dropped _ _ _ =>
        cases hxp : x.pair <;>
          simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
            TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
            TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below, TcpProtoSpec.HostForm.Holds,
            hrec_empty] at hfe hevok
      | reset _ _ _ =>
        cases hxp : x.pair <;>
          simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
            TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
            TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below, TcpProtoSpec.HostForm.Holds,
            hrec_empty] at hfe hevok
      | rebuilt _ =>
        simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] at hfe

end TcpLayerAcceptance
