import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSend

/-! # Phase 2 `call_send` (`Tcp.host_call` on `TcpHostCall.Send`)

Proves `Phase2Data.call_send`: for every state `(s, l, h)` satisfying
`TcpTopRel`, every timestamp `now`, every handle `nm`, `urgent`, `data`, `out`,
`tcpHostApi.call s now (.Send nm urgent, data, out)` succeeds and preserves
`TcpTopRel`, `At`, and `OnTime`:
* Missing slot / stale generation / `Closed`: logs `.hostRefused t ask .connectionDoesNotExist`.
* Live row refusal (`RemoteSocketUnspecified` on `Listen`, `ConnectionClosing`
  when `send.fin ≠ .None` or closing state, `InsufficientResources` when send
  ring lacks room): logs `.host (.conn (tcpNameId nm) ⟨none, none, .entry (.refused t call why)⟩)`.
* Live row accepted (`Ok ()`): appends `data` to `row.send_buffer`, sets
  `owes := true`, updates `send_cold`/`cold_mask` if `urgent = true`, and logs
  `.host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t (.send (tcpOcts data.val) urgent false))⟩)`.
-/

theorem map_send_call_error (e : user.CallError) (te : fictionet_interface_streams.tcp.TcpError)
    (hte : tcp_error_of e = ok te)
    (hnot_dne : e ≠ .ConnectionDoesNotExist)
    (hvalid : e = .RemoteSocketUnspecified ∨ e = .ConnectionClosing ∨ e = .InsufficientResources) :
    ∃ why : CallError,
      tcpErrorMatches te why ∧
      (e = .RemoteSocketUnspecified → why = .remoteSocketUnspecified) ∧
      (e = .ConnectionClosing → why = .connectionClosing) ∧
      (e = .InsufficientResources → why = .insufficientResources) := by
  rcases hvalid with rfl | rfl | rfl
  · simp [tcp_error_of] at hte; subst hte
    exact ⟨.remoteSocketUnspecified, trivial, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
  · simp [tcp_error_of] at hte; subst hte
    exact ⟨.connectionClosing, trivial, (fun h => by cases h), fun _ => rfl, (fun h => by cases h)⟩
  · simp [tcp_error_of] at hte; subst hte
    exact ⟨.insufficientResources, trivial, (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩

theorem urgentEndOffset_snoc_send {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) (urgent push : Bool) :
    urgentEndOffset (tr ++ [.user t (.send d urgent push)]) =
      if urgent then some (written tr + d.length) else urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases urgent <;> rfl

private theorem withPrefix_snoc_s (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have aux : ∀ acc l, withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
    intro acc l; induction l generalizing acc with
    | nil => simp [withPrefixAux]
    | cons x xs ih => simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]
  simpa [withPrefix] using aux [] p

/-- Read the send history and acknowledged byte offset from a checked endpoint trace. -/
theorem seqState_ackedStreamOffset {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List (Entry Msg)) (hshape : ShapeOk tr)
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) :
    ((sndState a (proj tr)).iss = none ∧ TcpProtoSpec.SendStream.NoIss a (proj tr) ∧
      sentNew a tr = 0 ∧ ackedStreamOffset a (proj tr) = 0) ∨
    ∃ s U, (sndState a (proj tr)).iss = some s ∧
      TcpProtoSpec.SendStream.HasIss (fun _ _ => True) a (proj tr) s (sentNew a tr) U ∧
      U = ackedStreamOffset a (proj tr) + if (sndState a (proj tr)).synAcked then 1 else 0 := by
  refine TcpProtoSpec.SendStream.snoc_induct
    (P := fun tr => ShapeOk tr → (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
      ((sndState a (proj tr)).iss = none ∧ TcpProtoSpec.SendStream.NoIss a (proj tr) ∧
        sentNew a tr = 0 ∧ ackedStreamOffset a (proj tr) = 0) ∨
      ∃ s U, (sndState a (proj tr)).iss = some s ∧
        TcpProtoSpec.SendStream.HasIss (fun _ _ => True) a (proj tr) s (sentNew a tr) U ∧
        U = ackedStreamOffset a (proj tr) + if (sndState a (proj tr)).synAcked then 1 else 0)
    ?_ ?_ tr hshape hev
  · intro _ _
    have h0 : (sndState a (proj ([] : List (Entry Msg)))).iss = none := by
      simp [proj, sndState, withPrefix, withPrefixAux, SndState.init]
    exact Or.inl ⟨h0, TcpProtoSpec.SendStream.noIss_inv (net := net) (cfg := cfg) _
      (by simp [proj, withPrefix, withPrefixAux]) h0,
      by simp [sentNew, prefixes, prefixesAux],
      by simp [ackedStreamOffset, proj, withPrefix, withPrefixAux]⟩
  · intro l en ih hshape hev
    have hshapeL : ShapeOk l := fun e he => hshape e (List.mem_append_left _ he)
    have hen := hshape en (by simp)
    rw [TcpProtoSpec.SendStream.proj_snoc] at hev ⊢
    rw [TcpProtoSpec.SendStream.sentNew_snoc]
    cases en with
    | sent x m =>
      simp only [Entry.event?, Option.toList_some] at hev ⊢
      obtain ⟨hevL, hev1⟩ := TcpProtoSpec.SendStream.allOk_snoc hev
      have hsend : SendOk net cfg a (proj l) x := hev1.2.2.2.2.2.2
      have hack_sent : ∀ (hnone_or : (sndState a (proj l)).iss = none ∨ (sndState a (proj l)).iss.isSome = true),
          ackedStreamOffset a (proj l ++ [.sent x]) = ackedStreamOffset a (proj l) := by
        intro _
        unfold ackedStreamOffset
        rw [withPrefix_snoc_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        cases hi0 : (sndState a (proj l)).iss with
        | none => simp
        | some s0 =>
          have huna_eq : (sndStep a (sndState a (proj l)) (proj l, .sent x)).una = (sndState a (proj l)).una := by
            unfold sndStep; dsimp only; split_ifs <;> simp [hi0]
          rw [huna_eq, TcpProtoSpec.SendStream.lt32_self]; simp
      rcases ih hshapeL hevL with ⟨hiss0, hn, hN, hack0⟩ | ⟨s, U, hiss, hi, hU⟩
      · rw [hN, Nat.zero_add]
        have hka : keepAliveForm (sndState a (proj l)) x.seg = false := by
          simp [keepAliveForm, hn.synAcked]
        rcases TcpProtoSpec.SendStream.noIss_send hn hev1 with hrst | ⟨hsyn, hrst⟩ | ⟨hsyn, hrst, -, hdata, -⟩
        · have hz : newOctets a (proj l) x.seg = 0 := by simp [newOctets, streamSend, hrst]
          have hiss' : (sndState a (proj l ++ [.sent x])).iss = none := by
            rw [TcpProtoSpec.ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hiss0]
          exact Or.inl ⟨hiss', TcpProtoSpec.SendStream.noIss_inv _ hev hiss', hz, by rw [hack_sent (Or.inl hiss0), hack0]⟩
        · right
          obtain ⟨h1, h2⟩ := TcpProtoSpec.SendStream.hasIss_first (V := fun _ _ => True) hn hiss0 hsend hsyn hrst
            (fun _ _ _ => trivial)
          have hsa' : (sndState a (proj l ++ [.sent x])).synAcked = false := by
            rw [TcpProtoSpec.ZeroWindow.sndState_append]; unfold sndStep
            simp [hrst, hka, hiss0, Segment.isSyn, hsyn, hn.synAcked]
          exact ⟨_, 0, h1, h2, by simp only [hack_sent (Or.inl hiss0), hack0, hsa']; rfl⟩
        · have hz : newOctets a (proj l) x.seg = 0 := by unfold newOctets; simp [hdata]
          have hiss' : (sndState a (proj l ++ [.sent x])).iss = none := by
            rw [TcpProtoSpec.ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hiss0, hka, Segment.isSyn, hsyn]
          exact Or.inl ⟨hiss', TcpProtoSpec.SendStream.noIss_inv _ hev hiss', hz, by rw [hack_sent (Or.inl hiss0), hack0]⟩
      · right
        have hsa := TcpProtoSpec.SendStream.synAcked_peerSyn (proj l) hevL
        have hsa_eq : (sndState a (proj l ++ [.sent x])).synAcked = (sndState a (proj l)).synAcked := by
          rw [TcpProtoSpec.ZeroWindow.sndState_append]; unfold sndStep; dsimp only; split_ifs <;> simp [hiss]
        refine ⟨s, U, TcpProtoSpec.SendStream.iss_stays (proj l) (.sent x) hiss, ?_,
          by simp only [hack_sent (Or.inr (by rw [hiss]; rfl)), hsa_eq]; exact hU⟩
        by_cases hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a (proj l)) x.seg) = true
        · exact TcpProtoSpec.SendStream.hasIss_skip hi hskip
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hskip
          exact TcpProtoSpec.SendStream.hasIss_stream hi hiss hsa hsend hskip.1 hskip.2 (fun _ _ _ => trivial)
    | received r m =>
      simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
      obtain ⟨hevL, -⟩ := TcpProtoSpec.SendStream.allOk_snoc hev
      rcases ih hshapeL hevL with ⟨hiss0, hn, hN, hack0⟩ | ⟨s, U, hiss, hi, hU⟩
      · have hiss' := TcpProtoSpec.SendStream.iss_none_quiet (e := .received r) hiss0 rfl
        have hack' : ackedStreamOffset a (proj l ++ [.received r]) = 0 := by
          unfold ackedStreamOffset
          rw [withPrefix_snoc_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [hiss0, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hack0
        exact Or.inl ⟨hiss', TcpProtoSpec.SendStream.noIss_inv _ hev hiss', hN, hack'⟩
      · obtain ⟨U', hi'⟩ := TcpProtoSpec.SendStream.hasIss_received (r := r) hi hiss
          (TcpProtoSpec.SendStream.sndShift_le _ hevL)
        refine Or.inr ⟨s, U', TcpProtoSpec.SendStream.iss_stays (proj l) _ hiss, hi', ?_⟩
        set before := sndState a (proj l)
        set after := sndState a (proj l ++ [.received r])
        have hafter_eq : after = sndStep a before (proj l, .received r) :=
          TcpProtoSpec.ZeroWindow.sndState_append a (proj l) (.received r)
        have hack' : ackedStreamOffset a (proj l ++ [.received r]) =
            if before.iss.isSome && lt32 before.una after.una then
              ackedStreamOffset a (proj l) +
                ((after.una - before.una).toNat - if !before.synAcked && after.synAcked then 1 else 0)
            else ackedStreamOffset a (proj l) := by
          unfold ackedStreamOffset
          rw [withPrefix_snoc_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [show sndStep a (sndState a (proj l)) (proj l, .received r) = after from hafter_eq.symm]
          rfl
        have hF : (ourFinSeq (proj l)).isSome.toNat ≤ 1 := by cases (ourFinSeq (proj l)).isSome <;> decide
        have hF' : (ourFinSeq (proj l ++ [.received r])).isSome.toNat ≤ 1 := by
          cases (ourFinSeq (proj l ++ [.received r])).isSome <;> decide
        have hspan := hi.span; have huLe := hi.uLe
        have hspan' := hi'.span; have huLe' := hi'.uLe
        by_cases hlt : lt32 before.una after.una = true
        · have hdlt : 0 < (after.una - before.una).toNat ∧ (after.una - before.una).toNat < 2 ^ 31 := by
            rw [TcpProtoSpec.SendStream.lt32_toNat] at hlt; simpa using hlt
          have hpos_a : after.una = s + UInt32.ofNat (U + (after.una - before.una).toNat) := by
            have h1 := TcpProtoSpec.SendStream.pos_of before.una after.una
            conv at h1 => rhs; lhs; rw [hi.una]
            rwa [TcpProtoSpec.SendStream.pos_add] at h1
          have hU'_eq : U' = U + (after.una - before.una).toNat := by
            have heq_u : s + UInt32.ofNat U' = s + UInt32.ofNat (U + (after.una - before.una).toNat) :=
              hi'.una.symm.trans hpos_a
            rcases Nat.le_total U' (U + (after.una - before.una).toNat) with hle | hle
            · exact TcpProtoSpec.SendStream.pos_inj s heq_u hle (by omega)
            · exact (TcpProtoSpec.SendStream.pos_inj s heq_u.symm hle (by omega)).symm
          have hsa_after : (sndState a (proj l ++ [.received r])).synAcked = true := by
            change after.synAcked = true
            rw [hafter_eq]; unfold sndStep; dsimp only
            by_cases hc : (r.d.action == .process && r.seg.header.flags.ack && before.iss.isSome) = true
            · simp only [hc, ↓reduceIte]
              by_cases hadv : (lt32 before.una r.seg.header.ack && le32 r.seg.header.ack before.nxt) = true
              · simp only [hadv, Bool.and_true]
                cases hsa0 : before.synAcked
                · have hU0 := hi.uZero hsa0
                  have huna_s : before.una = s := by rw [hi.una, hU0]; simp
                  simp [hiss, huna_s]
                · simp
              · exfalso
                have huna_same : after.una = before.una := by
                  rw [hafter_eq]; unfold sndStep; simp [hc, hadv]
                rw [huna_same, TcpProtoSpec.SendStream.lt32_self] at hlt; cases hlt
            · exfalso
              have huna_same : after.una = before.una := by
                rw [hafter_eq]; unfold sndStep; simp only [hc, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
              rw [huna_same, TcpProtoSpec.SendStream.lt32_self] at hlt; cases hlt
          have hsa_after' : after.synAcked = true := hsa_after
          rw [hack']
          simp only [show before.iss.isSome = true from by rw [hiss]; rfl, hlt, Bool.and_self, ↓reduceIte,
            hsa_after, hsa_after', hU'_eq]
          cases hsa0 : before.synAcked
          · have hU0 := hi.uZero hsa0
            rw [hsa0] at hU; simp at hU ⊢; omega
          · rw [hsa0] at hU; simp at hU ⊢; omega
        · have hlt_f : lt32 before.una after.una = false := Bool.eq_false_iff.mpr hlt
          have hsame : after.una = before.una ∧ after.synAcked = before.synAcked := by
            rw [hafter_eq]; unfold sndStep; dsimp only
            by_cases hc : (r.d.action == .process && r.seg.header.flags.ack && before.iss.isSome) = true
            · simp only [hc, ↓reduceIte]
              by_cases hadv : (lt32 before.una r.seg.header.ack && le32 r.seg.header.ack before.nxt) = true
              · exfalso
                have huna_ak : after.una = r.seg.header.ack := by
                  rw [hafter_eq]; unfold sndStep; simp [hc, hadv]
                rw [huna_ak, (Bool.and_eq_true _ _).mp hadv |>.1] at hlt_f; cases hlt_f
              · simp [hadv]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> exact ⟨rfl, rfl⟩
          have hU'_eq : U' = U := by
            have heq_u : s + UInt32.ofNat U' = s + UInt32.ofNat U := by
              rw [← hi'.una, ← hi.una, hsame.1]
            rcases Nat.le_total U' U with hle | hle
            · exact TcpProtoSpec.SendStream.pos_inj s heq_u hle (by omega)
            · exact (TcpProtoSpec.SendStream.pos_inj s heq_u.symm hle (by omega)).symm
          have hsa_same : (sndState a (proj l ++ [.received r])).synAcked = before.synAcked := hsame.2
          rw [hack']
          simp only [hlt_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hsa_same, hU'_eq]
          exact hU
    | wire e =>
      simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
      have htx : e.tx? = none := by cases e <;> first | rfl | exact False.elim hen
      have hrx : e.rx? = none := by cases e <;> first | rfl | exact False.elim hen
      have hsnd_eq : sndState a (proj l ++ [e]) = sndState a (proj l) := by
        rw [TcpProtoSpec.ZeroWindow.sndState_append]; cases e <;> first | rfl | exact False.elim hen
      have hack_eq : ackedStreamOffset a (proj l ++ [e]) = ackedStreamOffset a (proj l) := by
        unfold ackedStreamOffset
        rw [withPrefix_snoc_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        have : sndStep a (sndState a (proj l)) (proj l, e) = sndState a (proj l) := by
          cases e <;> first | rfl | exact False.elim hen
        rw [this, TcpProtoSpec.SendStream.lt32_self]; simp
      obtain ⟨hevL, -⟩ := TcpProtoSpec.SendStream.allOk_snoc hev
      rcases ih hshapeL hevL with ⟨hiss0, hn, hN, hack0⟩ | ⟨s, U, hiss, hi, hU⟩
      · have hiss' := TcpProtoSpec.SendStream.iss_none_quiet hiss0 htx
        exact Or.inl ⟨hiss', TcpProtoSpec.SendStream.noIss_inv _ hev hiss', hN, by rw [hack_eq, hack0]⟩
      · exact Or.inr ⟨s, U, TcpProtoSpec.SendStream.iss_stays (proj l) _ hiss,
          TcpProtoSpec.SendStream.hasIss_other hi htx hrx, by simp only [hack_eq, hsnd_eq]; exact hU⟩
    | user t uc =>
      cases uc with
      | close =>
        simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
        have hsnd_eq : sndState a (proj l ++ [.closeRequested t]) = sndState a (proj l) := by
          rw [TcpProtoSpec.ZeroWindow.sndState_append]; rfl
        have hack_eq : ackedStreamOffset a (proj l ++ [.closeRequested t]) = ackedStreamOffset a (proj l) := by
          unfold ackedStreamOffset
          rw [withPrefix_snoc_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only; change (if _ && lt32 (sndState a (proj l)).una (sndState a (proj l)).una then _ else _) = _
          rw [TcpProtoSpec.SendStream.lt32_self]; simp
        obtain ⟨hevL, -⟩ := TcpProtoSpec.SendStream.allOk_snoc hev
        rcases ih hshapeL hevL with ⟨hiss0, hn, hN, hack0⟩ | ⟨s, U, hiss, hi, hU⟩
        · have hiss' := TcpProtoSpec.SendStream.iss_none_quiet (e := .closeRequested t) hiss0 rfl
          exact Or.inl ⟨hiss', TcpProtoSpec.SendStream.noIss_inv _ hev hiss', hN, by rw [hack_eq, hack0]⟩
        · exact Or.inr ⟨s, U, TcpProtoSpec.SendStream.iss_stays (proj l) _ hiss,
            TcpProtoSpec.SendStream.hasIss_other hi rfl rfl, by simp only [hack_eq, hsnd_eq]; exact hU⟩
      | _ =>
        simp only [Entry.event?, Option.toList_none, List.append_nil, Nat.add_zero] at hev ⊢
        exact ih hshapeL hev
    | _ =>
      simp only [Entry.event?, Option.toList_none, List.append_nil, Nat.add_zero] at hev ⊢
      exact ih hshapeL hev

/-- **Before our SYN is acknowledged no stream octet is**: on a log whose
entries are entered with their values and each correct after the ones before,
an unacknowledged SYN (`synAcked = false`) leaves the acknowledged stream offset
at 0 (`seqState_ackedStreamOffset`, `HasIss.uZero`). -/
theorem ackedStreamOffset_zero_of_synAcked_false {net : Network} {cfg : LocalConfig}
    {a : Agreed} (tr : List (Entry Msg)) (hshape : ShapeOk tr)
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (hsa : (sndState a (proj tr)).synAcked = false) :
    ackedStreamOffset a (proj tr) = 0 := by
  rcases seqState_ackedStreamOffset tr hshape hev with ⟨-, -, -, h0⟩ | ⟨_, U, -, hi, hU⟩
  · exact h0
  · have hU0 := hi.uZero hsa
    rw [hsa] at hU
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hU
    omega

#print axioms ackedStreamOffset_zero_of_synAcked_false

/-- The acknowledged stream offset of a record whose row has not sent its FIN:
SND.UNA - ISS - 1 once the SYN is acknowledged (`textStart row - (ISS + 1)`). -/
theorem ackedStreamOffset_eq_of_noFin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {last : Inc Msg} {net : Network}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      last.agreed (entries last.log) last.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm row last)
    (hft : HasFourTuple row.state)
    (hfin : row.send.fin = .None ∨ row.send.fin = .Queued)
    (hiss_le : row.send.iss.val ≤ row.send.una.val)
    (huna_le : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmax_le_buf : row.send.max.val ≤ textStart row + row.send_buffer.len.val) :
    ackedStreamOffset last.agreed last.proto = textStart row - (row.send.iss.val + 1) := by
  have hofin : ourFinSeq last.proto = none := (hm.fin_sent_iff hft).2 hfin
  have hwr := hm.written_eq hft
  have hsb : (sendStream (entries last.log)).length =
      textStart row - (row.send.iss.val + 1) + row.send_buffer.len.val := by
    have h0 := (hm.send_buf_bytes hft).1
    rcases hfin with h | h <;> rw [h] at h0 <;> simpa only [Nat.sub_zero] using h0
  have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
  have hlp : proj (entries last.log) = last.proto := rfl
  rcases seqState_ackedStreamOffset (entries last.log) htr.1 htr.events_ok with
    ⟨hiss0, _, hN, hack0⟩ | ⟨s, U, hiss, hi, hU⟩
  · rw [hlp] at hiss0 hack0
    have heq_im : row.send.max.val = row.send.iss.val := by
      by_contra hne
      have hss := hm.snd_sync hft (by omega)
      have h1 := hss.1; rw [hiss0] at h1; cases h1
    have heq_iu : row.send.una.val = row.send.iss.val := by omega
    unfold textStart; rw [heq_iu, hack0]; omega
  · rw [hlp] at hiss hi hU
    have hlt_im : row.send.iss.val < row.send.max.val := by
      by_contra hge
      have hnil := (hm.unsent_syn_no_syns hft (by omega)).1
      have hno : (sndState last.agreed last.proto).iss = none := by
        have hgo : ∀ p0, ourSyns p0 = [] → (sndState last.agreed p0).iss = none := by
          intro p0
          induction p0 using List.reverseRecOn with
          | nil => intro _; rfl
          | append_singleton pre ev0 ih =>
            intro hos
            have hos_pre : ourSyns pre = [] := by
              unfold ourSyns txs at hos ⊢
              rw [List.filterMap_append, List.map_append, List.filter_append] at hos
              exact (List.append_eq_nil_iff.mp hos).1
            have hpre := ih hos_pre
            rw [TcpProtoSpec.ZeroWindow.sndState_append]; unfold sndStep
            cases ev0 with
            | sent tx0 =>
              have hns : tx0.seg.isSyn = false := by
                by_contra hs; have hs' := Bool.eq_true_of_not_eq_false hs
                have hmem : tx0.seg ∈ ourSyns (pre ++ [.sent tx0]) := by
                  unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
                  exact List.mem_append_right _ (by simp [Event.tx?, hs'])
                rw [hos] at hmem; cases hmem
              dsimp only; split_ifs with h1 h2 <;> first | exact hpre | exact absurd h2 (by rw [hns]; decide) | (rw [hpre]; exact hpre)
            | received _ => dsimp only; simp [hpre]
            | _ => exact hpre
        exact hgo last.proto hnil
      rw [hno] at hiss; cases hiss
    have hss := hm.snd_sync hft hlt_im
    dsimp only at hss
    have hnxt_eq : (sndState last.agreed last.proto).nxt = s + UInt32.ofNat (1 + sentNew last.agreed (entries last.log)) := by
      have := hi.nxt; rw [hofin] at this; simpa using this
    have huLe : U ≤ 1 + sentNew last.agreed (entries last.log) := by
      have := hi.uLe; rw [hofin] at this; simpa using this
    have hspan := hi.span
    have hdiff_sub : ((sndState last.agreed last.proto).nxt - (sndState last.agreed last.proto).una).toNat =
        1 + sentNew last.agreed (entries last.log) - U := by
      rw [hnxt_eq, hi.una, TcpProtoSpec.SendStream.sub_pos]
      have hdm : 1 + sentNew last.agreed (entries last.log) = U + (1 + sentNew last.agreed (entries last.log) - U) := by omega
      have h1 : U % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have h2 : (1 + sentNew last.agreed (entries last.log) - U) < 2 ^ 32 := by omega
      rw [hdm, Nat.add_mod, Nat.mod_eq_of_lt h2]
      omega
    have hdiff_row : ((sndState last.agreed last.proto).nxt - (sndState last.agreed last.proto).una).toNat =
        row.send.max.val - row.send.una.val := by
      rw [hss.2.2.1, hss.2.1, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have h1 : row.send.max.val % 4294967296 = (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1; omega
      omega
    by_cases heq_ui : row.send.una.val = row.send.iss.val
    · have hts_eq : textStart row = row.send.iss.val + 1 := by unfold textStart; omega
      have hU_zero : U = 0 := by omega
      rw [hts_eq]; omega
    · have hts_eq : textStart row = row.send.una.val := by unfold textStart; omega
      have hU_val : U = row.send.una.val - row.send.iss.val := by omega
      cases hsa : (sndState last.agreed last.proto).synAcked
      · have hU0 := hi.uZero hsa; omega
      · rw [hsa] at hU; simp at hU; rw [hts_eq]; omega

/-- **The acknowledged stream offset of a record whose row has sent its FIN,
not yet acknowledged**: SND.UNA - ISS - 1 once the SYN is acknowledged, the
sibling of `TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`. The FIN sits
just past the text (`hat`, RFC 9293 section 3.10.4: "queue this until all
preceding SENDs have been segmentized, then form a FIN segment") and SND.MAX
just past the FIN (`hmax`); the log's SND.NXT is ISS + 1 + the octets sent
+ 1, so its SND.UNA, read against SND.MAX, is ISS + (SND.UNA - ISS). -/
theorem ackedStreamOffset_eq_of_finSent {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {last : Inc Msg} {net : Network}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      last.agreed (entries last.log) last.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm row last)
    (hft : HasFourTuple row.state) {at' : U64} (hfin : row.send.fin = .Sent at')
    (hsa : row.send.iss.val < row.send.una.val)
    (hunacked : row.send.una.val ≤ at'.val)
    (hat : at'.val = textStart row + row.send_buffer.len.val)
    (hmax : at'.val + 1 = row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826) :
    ackedStreamOffset last.agreed last.proto = row.send.una.val - (row.send.iss.val + 1) := by
  have hofin : ourFinSeq last.proto = some (UInt32.ofNat at'.val) := (hm.fin_sent_iff hft).1 at' hfin
  have hts : textStart row = row.send.una.val := by unfold textStart; omega
  have hwr := hm.written_eq hft
  rw [Nat.max_eq_left (by omega : textStart row ≤ row.send.max.val)] at hwr
  have hsb : (sendStream (entries last.log)).length =
      textStart row - (row.send.iss.val + 1) + row.send_buffer.len.val := by
    have h0 := (hm.send_buf_bytes hft).1
    rw [hfin] at h0
    simpa only [show ¬ at'.val < row.send.una.val by omega, ↓reduceIte, Nat.sub_zero] using h0
  have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
  have hlp : proj (entries last.log) = last.proto := rfl
  have hss := hm.snd_sync hft (by omega)
  dsimp only at hss
  rcases seqState_ackedStreamOffset (entries last.log)
      htr.1 htr.events_ok with
    ⟨hiss0, -, -, -⟩ | ⟨s, U, -, hi, hU⟩
  · rw [hlp] at hiss0
    have h1 := hss.1
    rw [hiss0] at h1
    cases h1
  · rw [hlp] at hi hU
    have hnxt_eq : (sndState last.agreed last.proto).nxt =
        s + UInt32.ofNat (1 + sentNew last.agreed (entries last.log) + 1) := by
      have := hi.nxt; rw [hofin] at this; simpa using this
    have huLe : U ≤ 1 + sentNew last.agreed (entries last.log) + 1 := by
      have := hi.uLe; rw [hofin] at this; simpa using this
    have hspan := hi.span
    have hdiff_sub : ((sndState last.agreed last.proto).nxt -
        (sndState last.agreed last.proto).una).toNat =
        1 + sentNew last.agreed (entries last.log) + 1 - U := by
      rw [hnxt_eq, hi.una]
      exact TcpProtoSpec.SendStream.sub_pos_le s huLe (by omega)
    have hdiff_row : ((sndState last.agreed last.proto).nxt -
        (sndState last.agreed last.proto).una).toNat = row.send.max.val - row.send.una.val := by
      rw [hss.2.2.1, hss.2.1, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have h1 : row.send.max.val % 4294967296 =
          (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1; omega
      omega
    have hU_val : U = row.send.una.val - row.send.iss.val := by omega
    have hsyn : (sndState last.agreed last.proto).synAcked = true := by
      rw [hss.2.2.2.1]; exact decide_eq_true hsa
    rw [hsyn] at hU
    simp only [↓reduceIte] at hU
    omega

#print axioms ackedStreamOffset_eq_of_finSent

/-- A SEND keeps the initial window's bit: the urgent path's `refresh_cold_mask` keeps
`COLD_IW`, the plain path keeps the mask. -/
theorem send_data_iw_kept {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (data : Slice U8) (urgent : Bool)
    (res : core.result.Result Unit user.CallError) (hwf : RingWf lw c.send_buffer)
    (h : user.Conn.send_data bR bM eR eM c data urgent = ok (res, c')) :
    (c'.cold_mask.val &&& conn.COLD_IW.val) = (c.cold_mask.val &&& conn.COLD_IW.val) := by
  unfold user.Conn.send_data at h
  obtain ⟨o, ho, -, -, -, -⟩ := user_send_refusal_spec c
  rw [ho, bind_ok] at h
  cases o with
  | some e => simp only at h; rw [(Prod.mk.inj (TcpLayerArrive.ok_inj h)).2.symm]
  | none =>
    simp only at h
    obtain ⟨pl, hpl, -⟩ := user_send_past_limit_spec eR eM lw c
    rw [hpl, bind_ok] at h
    rcases Bool.eq_false_or_eq_true pl with rfl | rfl
    · simp only [↓reduceIte] at h; rw [(Prod.mk.inj (TcpLayerArrive.ok_inj h)).2.symm]
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rm, hrm, -⟩ := ring_room_spec lw c.send_buffer hwf
    rw [hrm, bind_ok] at h
    by_cases hgt : Slice.len data > rm
    · simp only [hgt, ↓reduceIte] at h; rw [(Prod.mk.inj (TcpLayerArrive.ok_inj h)).2.symm]
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨taken, r', hwr, -⟩ := ring_write_spec lw c.send_buffer data hwf
    simp only [hwr, bind_ok, uncurry_apply_pair] at h
    cases urgent with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [(Prod.mk.inj (TcpLayerArrive.ok_inj h)).2.symm]
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      set i2 := core.num.U64.saturating_add c.incarnation.send.iss 1#u64
      obtain ⟨text_start, hts, -⟩ := max64_spec c.incarnation.send.una i2
      set endU := core.num.U64.saturating_add text_start (UScalar.cast .U64 r'.len)
      obtain ⟨m, hc1, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
        { c with
          owes := true
          send_buffer := r'
          incarnation.send_cold := { c.incarnation.send_cold with urgent := endU, urgent_active := (r'.len > 0#usize) } }
      have hiw := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM _ m hc1
      rw [hts, bind_ok, hc1, bind_ok] at h
      rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj h)).2]
      exact hiw

end TcpLayerTopDataSend
