import TcpLayerTopStreamClosed
import TcpLayerTopAssembly
import TcpLayerTopDataUserHelpers
import TcpProtoSpec.SendStream
import TcpLayerTopRowsInvPlusSteps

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSend

private theorem map_send_call_error (e : user.CallError) (te : fictionet_interface_streams.tcp.TcpError)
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

private theorem urgentEndOffset_snoc_send {Message : Type} (tr : List (Entry Message))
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
  rcases seqState_ackedStreamOffset (entries last.log) htr.1 htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 with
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
      htr.1 htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 with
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
private theorem send_data_iw_kept {B E : Type}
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

/-- Phase 2 `call_send`: `Tcp.host_call` on `TcpHostCall.Send nm urgent`. -/
theorem call_send_records {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (urgent : Bool) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key s cs l h now
      (.Send nm urgent, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let q : HostQ := (.Send nm urgent, data, out)
  have hicmp := hrel.kept.allowed.2.2.2.2.1
  -- Step 1: `Tcp.step_clock`
  have ⟨hstep_clk, hnow1_val, hs1_eq⟩ := tcp_step_clock_spec mem s now
  set now1 : U64 := if now > s.clock then now else s.clock
  set s1 : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have ht_eq : now1.val = t := by
    rw [hnow1_val, hrel.clock_inv.clock_eq]; rfl
  have hs1_rows : s1.rows = s.rows := by rw [hs1_eq]
  have hs1_clk : s1.clock = now1 := by rw [hs1_eq]
  have hs1_owed : s1.owed = s.owed := by rw [hs1_eq]
  have hs1_start : s1.owed_start = s.owed_start := by rw [hs1_eq]
  have hs1_len : s1.owed_len = s.owed_len := by rw [hs1_eq]
  have hs1_key : s1.key = s.key := by rw [hs1_eq]
  have hs1_turn : s1.turn = s.turn := by rw [hs1_eq]
  have hs1_rep : s1.reports_owed = s.reports_owed := by rw [hs1_eq]
  have hs1_adv : s1.advice_owed = s.advice_owed := by rw [hs1_eq]
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by rw [hs1_eq]
  have hs1_da : s1.deferred_at = s.deferred_at := by rw [hs1_eq]
  -- Step 2: `Tcp.host_send`
  have hcnt_ex : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n :=
    let ⟨n, hc, _⟩ := hrows.count_ok; ⟨n, hc⟩
  have hwf_send : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer := by
    intro row hr
    rw [hs1_rows] at hr
    exact (hrows.slot_wf nm.row row (slotSome_of_row_some laws hcnt_ex hr)).2.1
  obtain ⟨ans, s2, hsend, h2_clk, h2_owed, h2_start, h2_len, h2_key, h2_turn, h2_rep, h2_adv,
    h2_dm, h2_da, h2_cnt, h2_other, h2_none, h2_some⟩ :=
    tcp_host_send_spec mem laws s1 now1 nm data urgent hwf_send
  have hcall_ok : (tcpHostApi mem).call s now q = ok ((ans, out), s2) := by
    simp only [tcpHostApi, Tcp.host_call, q, hstep_clk, bind_ok]
    change (do let (ans, s', out') ← (do let (tha, self2) ← Tcp.host_send mem s1 now1 nm data urgent; ok (tha, self2, out)); ok ((ans, out'), s')) = ok ((ans, out), s2)
    rw [hsend]; simp only [bind_ok]
    change (do let (ans, s', out') ← ok (ans, s2, out); ok ((ans, out'), s')) = ok ((ans, out), s2)
    simp only [bind_ok]; rfl
  have h2_clk' : s2.clock = now1 := h2_clk.trans hs1_clk
  have h2_owed' : s2.owed = s.owed := h2_owed.trans hs1_owed
  have h2_start' : s2.owed_start = s.owed_start := h2_start.trans hs1_start
  have h2_len' : s2.owed_len = s.owed_len := h2_len.trans hs1_len
  have h2_key' : s2.key = s.key := h2_key.trans hs1_key
  have h2_turn' : s2.turn = s.turn := h2_turn.trans hs1_turn
  have h2_rep' : s2.reports_owed = s.reports_owed := h2_rep.trans hs1_rep
  have h2_adv' : s2.advice_owed = s.advice_owed := h2_adv.trans hs1_adv
  have h2_dm' : s2.deferred_mask = s.deferred_mask := h2_dm.trans hs1_dm
  have h2_da' : s2.deferred_at = s.deferred_at := h2_da.trans hs1_da
  have h2_cnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
    rw [h2_cnt, hs1_rows]
  have h2_other' : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
    intro i hi; rw [h2_other i hi, hs1_rows]
  have hask_send : tcpReading.above (ups h) (.call q) =
      .call (tcpNameId nm) (.send (tcpOcts data.val) urgent false) := rfl
  -- Case split on slot `nm.row` in `s.rows`
  obtain ⟨o, _, hrow_s, _⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have ⟨hans, hs2_eq⟩ := h2_none (by rw [hs1_rows]; exact hrow_s)
    subst hans
    have hrows_all : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
      intro i; rw [hs2_eq, hs1_rows]
    have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
      hreads hrows hnb hdue now now1 q
      .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
      ⟨_, hask_send⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' (Or.inl hrows_all)
    exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot',
      cs, hR', hRows', hNB', hDue',
      fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩
  | some row =>
    have hslot : SlotSome mem s nm.row row := slotSome_of_row_some laws hcnt_ex hrow_s
    obtain ⟨hgen_ne, hgen_eq⟩ := h2_some row (by rw [hs1_rows]; exact hrow_s)
    by_cases hg : row.generation = nm.generation
    · -- Matching generation!
      obtain ⟨res, row', hsd, hrow'_at, hres_ok, hres_err⟩ := hgen_eq hg
      set now' : U64 := if now1 > row.now then now1 else row.now
      set row0 : conn.Conn Bf Rn := { row with now := now' }
      have hwf0 := hrows.slot_wf nm.row row hslot
      obtain ⟨res0, row0', hsd0, hwf_sbuf', hscap', hdef', hlim', herr_spec, hok_spec⟩ :=
        user_send_data_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) row0 data urgent hwf0.2.1
      rw [hsd0] at hsd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hsd)
      by_cases hcl : row.state = .Closed
      · -- Closed row -> `send_refusal` returns `some .ConnectionDoesNotExist` (or `.ConnectionClosing`? Wait: check!)
        -- Wait: on `Closed` row, can `row.send.fin ≠ .None`? Let's check `user_send_refusal_spec`!
        -- Wait: `RowsInv` does NOT say `Closed → send.fin = .None`!
        -- Let's handle BOTH `e = .ConnectionDoesNotExist` AND `e = .ConnectionClosing`?
        -- WAIT: on `Closed` row, `user.Conn.send_refusal` checks `send.fin == Fin::None` FIRST!
        -- Wait: in `TcpLayerTopDataSend`, if `row.state = .Closed` and `row.send.fin ≠ .None`, `send_refusal` returns `.ConnectionClosing`!
        -- And `tcp_error_of .ConnectionClosing = ok .ConnectionClosing` -> `tcpErrorMatches .ConnectionClosing .connectionClosing`!
        -- And `.hostRefused t ask .connectionClosing` is ALSO valid for `Closed` row (actually `hostRefused` takes ANY `why : CallError`)!
        -- Wait: let's check `kept_snoc_hostRefused` — `hostRefused` allows ANY `why` with `tcpErrorMatches te why`!
        obtain ⟨oref, href, href_none, href_dne, href_rsu, href_cl⟩ := user_send_refusal_spec row0
        have hres_is_err : ∃ e, res0 = .Err e := by
          cases res0 with
          | Ok u =>
            exfalso
            have hnone := (hok_spec rfl).1
            rw [href] at hnone
            have hor := (href_none.mp (TcpLayerArrive.ok_inj hnone)).2
            show False
            have : row0.incarnation.state = .Closed := hcl
            rcases hor with h | h | h | h <;> rw [this] at h <;> cases h
          | Err e => exact ⟨e, rfl⟩
        obtain ⟨e, rfl⟩ := hres_is_err
        obtain ⟨hrow'_eq, _⟩ := herr_spec e rfl
        obtain ⟨te, hte_eq, hans_eq⟩ := hres_err e rfl
        subst hans_eq
        have hwhy : ∃ why : CallError, tcpErrorMatches te why := by
          cases e <;> simp [tcp_error_of] at hte_eq <;> subst hte_eq <;>
            first | exact ⟨.connectionDoesNotExist, trivial⟩
                  | exact ⟨.connectionClosing, trivial⟩
                  | exact ⟨.connectionAlreadyExists, trivial⟩
                  | exact ⟨.remoteSocketUnspecified, trivial⟩
                  | exact ⟨.invalidRemote, trivial⟩
                  | exact ⟨.insufficientResources, trivial⟩
                  | exact False.elim (by
                      -- `PortInUse` is never returned by `send_data`
                      rcases (herr_spec .PortInUse rfl).2 with h1 | ⟨_, h2, _⟩
                      · rw [href] at h1
                        have hsome := TcpLayerArrive.ok_inj h1
                        by_cases hf : row0.send.fin = .None
                        · have : oref = some .ConnectionDoesNotExist := href_dne.mpr ⟨hf, hcl⟩
                          rw [this] at hsome; cases hsome
                        · have : oref = some .ConnectionClosing := href_cl.mpr (Or.inl hf)
                          rw [this] at hsome; cases hsome
                      · cases h2)
        obtain ⟨why, hwhy_m⟩ := hwhy
        have hrows_cl : ∃ i0 row_cl, SlotSome mem s i0 row_cl ∧ row_cl.state = .Closed ∧
            (∀ i, i ≠ i0 → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i0 =
              ok (some { row_cl with now := if now1 > row_cl.now then now1 else row_cl.now }) :=
          ⟨nm.row, row, hslot, hcl, h2_other', by
            show mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows nm.row = ok (some row0)
            rw [← hrow'_eq]; exact hrow'_at⟩
        have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
          hreads hrows hnb hdue now now1 q
          te why out (tcpNameId nm) hnow1_val hwhy_m ⟨_, hask_send⟩
          h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
          h2_cnt' (Or.inr hrows_cl)
        exact ⟨(.Refused te, out), s2, _, hcall_ok, hrel', hat', hot',
          cs, hR', hRows', hNB', hDue',
          fun hrec => TcpLayerTopRowsInvPlus.recordsInv_gone (row' := row0) hrec h2_cnt' h2_other' hslot
            (by rw [← hrow'_eq]; exact hrow'_at) (by show ¬ HasFourTuple row.state; rw [hcl]; exact id)
            (fun _ _ => rfl)⟩
      · -- Live non-Closed row (`row.state ≠ .Closed`)!
        have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
          unfold slotRecordId tcpNameId; rw [hg]
        have hinc_ex : ∃ inc, (cs (tcpNameId nm)).getLast? = some inc ∧
            RowMatchesInc (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row inc ∧
            row.generation.val > 0 := by
          cases hst : row.state with
          | Closed => exact absurd hst hcl
          | Listen =>
            obtain ⟨_, inc, hgl, hm, hgpos⟩ := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
            exact ⟨inc, by rw [← hrec_id]; exact hgl, by rw [← hrec_id]; exact hm, hgpos⟩
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
            obtain ⟨inc, hgl, hm, hgpos⟩ := (hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            exact ⟨inc, by rw [← hrec_id]; exact hgl, by rw [← hrec_id]; exact hm, hgpos⟩
        obtain ⟨last, hgl_last, hmatch0, hgen_pos⟩ := hinc_ex
        have hne_cs : cs (tcpNameId nm) ≠ [] := fun h0 => by rw [h0] at hgl_last; cases hgl_last
        obtain ⟨init, last_c, hsplit_c⟩ := (List.eq_nil_or_concat (cs (tcpNameId nm))).resolve_left hne_cs
        rw [List.concat_eq_append] at hsplit_c
        have hlast_eq : last_c = last := by
          rw [hsplit_c, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hgl_last
          exact Option.some.inj hgl_last
        rw [hlast_eq] at hsplit_c
        have hlast_tr : ∀ net, network last.pair = some net →
            EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
              last.agreed (entries (last.carried ++ last.own)) last.start.isReopened := by
          intro net hnet
          have hok := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
          obtain ⟨net0, hnet0, _, htr0⟩ := hok
          rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0; exact htr0
        have hlast_time : ∀ x ∈ entries (last.carried ++ last.own), x.time ≤ t := by
          intro x hx
          have h1 := inc_entries_time_le_of_host_le hreads hrel.clock_inv.host_time_le hmatch0.in_names
            last (by rw [hsplit_c]; simp) x hx
          rw [hrel.clock_inv.clock_eq] at h1
          exact Nat.le_trans h1 (latest_le_clock l now)
        obtain ⟨oref, href, href_none, href_dne, href_rsu, href_cl⟩ := user_send_refusal_spec row0
        have hnow_mono : row.now.val ≤ row0.now.val := by
          show row.now.val ≤ now'.val
          by_cases hgt : now1 > row.now
          · have : row.now.val < now1.val := hgt; simp [now', hgt]; omega
          · simp [now', hgt]
        cases res0 with
        | Err e =>
          obtain ⟨hrow'_eq, herr_disj⟩ := herr_spec e rfl
          obtain ⟨te, hte_eq, hans_eq⟩ := hres_err e rfl
          subst hans_eq
          have hnot_dne : e ≠ .ConnectionDoesNotExist := by
            intro heq; subst heq
            rcases herr_disj with h1 | ⟨_, h2, _⟩
            · rw [href] at h1
              have hcl0 := (href_dne.mp (TcpLayerArrive.ok_inj h1)).2
              exact hcl hcl0
            · cases h2
          have hvalid_e : e = .RemoteSocketUnspecified ∨ e = .ConnectionClosing ∨ e = .InsufficientResources := by
            rcases herr_disj with h1 | ⟨_, h2, _⟩
            · rw [href] at h1
              have ho_eq : oref = some e := TcpLayerArrive.ok_inj h1
              cases e with
              | RemoteSocketUnspecified => exact Or.inl rfl
              | ConnectionClosing => exact Or.inr (Or.inl rfl)
              | InsufficientResources => exact Or.inr (Or.inr rfl)
              | ConnectionDoesNotExist => exact absurd rfl hnot_dne
              | ConnectionAlreadyExists | InvalidRemote | PortInUse =>
                exfalso
                by_cases hf : row0.send.fin = .None
                · cases hst : row0.state with
                  | Closed => exact hcl hst
                  | Listen =>
                    have := href_rsu.mpr ⟨hf, hst⟩; rw [ho_eq] at this; cases this
                  | SynSent | SynReceived | Established | CloseWait =>
                    have := href_none.mpr ⟨hf, by simp [hst]⟩; rw [ho_eq] at this; cases this
                  | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
                    have := href_cl.mpr (Or.inr (by simp [hst])); rw [ho_eq] at this; cases this
                · have := href_cl.mpr (Or.inl hf); rw [ho_eq] at this; cases this
            · exact Or.inr (Or.inr h2)
          obtain ⟨why, hwhy_m, hwhy_rsu, hwhy_cl, hwhy_ir⟩ := map_send_call_error e te hte_eq hnot_dne hvalid_e
          let ent : Entry Msg := .refused t (.send (tcpOcts data.val) urgent false) why
          have hent_du : IsDataUserEntry ent := Or.inr (Or.inr (Or.inl ⟨t, tcpOcts data.val, urgent, false, why, rfl⟩))
          let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
          let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
          have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
            last.start.isReopened hent_du
          have htr_ok : ∀ net, network last.pair = some net →
              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
                last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened := by
            intro net hnet
            refine endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
              hmatch0.no_pending_obl hlast_time trivial trivial trivial ?_
            dsimp only [ent]
            rcases hvalid_e with rfl | rfl | rfl
            · have hwhy_eq := hwhy_rsu rfl; subst hwhy_eq
              rcases herr_disj with h1 | ⟨_, h2, _⟩
              · rw [href] at h1
                have hlis : row.state = .Listen := (href_rsu.mp (TcpLayerArrive.ok_inj h1)).2
                exact (hmatch0.listen_sync hlis).2.1
              · cases h2
            · have hwhy_eq := hwhy_cl rfl; subst hwhy_eq
              rcases herr_disj with h1 | ⟨_, h2, _⟩
              · rw [href] at h1
                have hcl_cond := href_cl.mp (TcpLayerArrive.ok_inj h1)
                have hnot_lis : row.state ≠ .Listen := by
                  intro hlis
                  have hps := (hrows.pre_sync_clean nm.row row hslot).2.1 hlis
                  rcases hcl_cond with hfin | hst <;> (try exact hfin hps.1)
                  have hlis' : row0.incarnation.state = .Listen := hlis
                  rcases hst with h | h | h | h | h <;> rw [hlis'] at h <;> cases h
                have hft : HasFourTuple row.state := by
                  cases hst : row.state <;> first | exact absurd hst hcl | exact absurd hst hnot_lis | exact trivial
                have hfin_ne : row.send.fin ≠ .None := by
                  rcases hcl_cond with hfin | hst
                  · exact hfin
                  · exact hmatch0.fin_in_closing hst
                exact ⟨(hmatch0.live_sync hft).1, (hmatch0.fin_called_iff hft).mp hfin_ne⟩
              · cases h2
            · have hwhy_eq := hwhy_ir rfl; subst hwhy_eq
              rcases herr_disj with h1 | ⟨h1, _, _⟩
              · rw [href] at h1
                exfalso
                have ho_eq : oref = some .InsufficientResources := TcpLayerArrive.ok_inj h1
                by_cases hf : row0.send.fin = .None
                · cases hst : row0.state with
                  | Closed => exact hcl hst
                  | Listen => have := href_rsu.mpr ⟨hf, hst⟩; rw [ho_eq] at this; cases this
                  | SynSent | SynReceived | Established | CloseWait =>
                    have := href_none.mpr ⟨hf, by simp [hst]⟩; rw [ho_eq] at this; cases this
                  | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
                    have := href_cl.mpr (Or.inr (by simp [hst])); rw [ho_eq] at this; cases this
                · have := href_cl.mpr (Or.inl hf); rw [ho_eq] at this; cases this
              · rw [href] at h1
                obtain ⟨hfin0, hst0⟩ := href_none.mp (TcpLayerArrive.ok_inj h1)
                have hft : HasFourTuple row.state := by
                  change HasFourTuple row0.incarnation.state
                  rcases hst0 with h | h | h | h <;> simp [HasFourTuple, h]
                have hnot_cl : (entries last.log).any Entry.closeCall ≠ true := by
                  intro hc
                  exact (hmatch0.fin_called_iff hft).mpr hc hfin0
                have hnot_lis : listening (entries last.log) = false := by
                  rw [hmatch0.listening_eq]
                  rcases hst0 with h | h | h | h <;> rw [show row.state = _ from h]
                exact ⟨(hmatch0.live_sync hft).1, hnot_cl, hnot_lis⟩
          have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0' last' := by
            rw [hrow'_eq]
            have hlog0 : last.log = last.carried ++ last.own := rfl
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            have hent_eq : entries last'.log = entries last.log ++ [ent] := by
              rw [hlog_eq, entries_snoc_entry]
            have hproto_eq : last'.proto = last.proto := by
              unfold Conn.proto; rw [hlog_eq]; exact hmeta.1
            have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn (tcpNameId nm) ⟨none, none, .entry ent⟩] := by
              rw [toHostLog_append]; rfl
            obtain ⟨hsync_set, hsync_cong, hsync_ecn, hsync_karn⟩ :=
              dataUser_preserves_sync (bufLaw laws) (runsLaw laws) hent_du hmatch0
                rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                rfl rfl rfl rfl rfl rfl rfl rfl rfl
            have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
            refine { hmatch0 with
              in_names := by rw [hto_snoc, names_append]; exact List.mem_append_left _ hmatch0.in_names
              crossing_offers := by rw [hproto_eq]; exact hmatch0.crossing_offers
              syn_sent_edge := hmatch0.syn_sent_edge
              syn_ack_ts_stamps := by rw [hproto_eq]; exact hmatch0.syn_ack_ts_stamps
              syn_recv_crossing_offer := by rw [hproto_eq]; exact hmatch0.syn_recv_crossing_offer
              settings_reads := by
                obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings last.agreed last'.agreed
                  last.start.isReopened last'.start.isReopened (entries last.log) [ent]
                  (by simp [ent, Entry.setting, UserCall.isSetting])
                rw [hent_eq, e1, e2, e3]
                exact hmatch0.settings_reads
              not_ended := by rw [hproto_eq]; exact hmatch0.not_ended
              not_awaiting_rst := by rw [hproto_eq]; exact hmatch0.not_awaiting_rst
              not_pending_abort := by rw [hproto_eq]; exact hmatch0.not_pending_abort
              no_abort_call := by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.2.2.trans hmatch0.no_abort_call
              no_owed_rst := by rw [hproto_eq]; exact hmatch0.no_owed_rst
              no_pending_obl := by rw [hent_eq]; exact noPending_snoc_dataUser hent_du hmatch0.no_pending_obl
              path_room := by rw [hproto_eq]; exact hmatch0.path_room
              sent_le_now := fun t0 ht0 => by
                rw [hproto_eq]
                exact (hmatch0.sent_le_now t0 (Nat.le_trans hnow_mono ht0)).trans
                  (hmatch0.sent_le_now row0.now.val hnow_mono).symm
              phase_eq := by rw [hproto_eq]; exact hmatch0.phase_eq
              listening_eq := by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans hmatch0.listening_eq
              listen_sync := fun hst => by
                obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hmatch0.listen_sync hst
                refine ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a1,
                  by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans a2,
                  by rw [hproto_eq]; exact a3, ?_, ?_, ?_⟩
                · rw [hto_snoc, awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ rfl]
                  exact a4
                · intro e0 he0
                  rw [hent_eq, List.mem_append, List.mem_singleton] at he0
                  rcases he0 with he0 | rfl
                  · exact a5 e0 he0
                  · trivial
                · intro x hx
                  let lev : Tagged Msg := ⟨none, none, .entry ent⟩
                  have hsub_eq : subLog (tcpNameId nm) (toHostLog (l ++ [ev])) =
                      subLog (tcpNameId nm) (toHostLog l) ++ [lev] := by
                    rw [hto_snoc, subLog_append]; simp [subLog, lev]
                  have hlen_own : last'.own.length = last.own.length + 1 := by simp [last']
                  rw [hsub_eq, hlen_own] at hx
                  have hsub_len : (subLog (tcpNameId nm) (toHostLog l) ++ [lev]).length =
                      (subLog (tcpNameId nm) (toHostLog l)).length + 1 := by simp
                  rw [hsub_len] at hx
                  have hdiff_eq : (subLog (tcpNameId nm) (toHostLog l)).length + 1 - (last.own.length + 1) =
                      (subLog (tcpNameId nm) (toHostLog l)).length - last.own.length := by omega
                  rw [hdiff_eq] at hx
                  have hdrop_app : (subLog (tcpNameId nm) (toHostLog l) ++ [lev]).drop
                      ((subLog (tcpNameId nm) (toHostLog l)).length - last.own.length) =
                      (subLog (tcpNameId nm) (toHostLog l)).drop
                        ((subLog (tcpNameId nm) (toHostLog l)).length - last.own.length) ++
                      [lev] := by
                    rw [List.drop_append_of_le_length (Nat.sub_le _ _)]
                  rw [hdrop_app, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact a6 x hx
                  · rfl
              syn_sent_syns := fun hss => by rw [hproto_eq]; exact hmatch0.syn_sent_syns hss
              syn_recv_passive := fun hsr => by rw [hproto_eq]; exact hmatch0.syn_recv_passive hsr
              syn_recv_listen_carried := fun hsr hop hftw => by
                have hph_snoc : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
                  rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
                  show phase last.agreed last.proto ≠ .start
                  rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]; dsimp only; decide
                have hlc : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
                  rw [hlog_eq]
                  exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by dsimp only [ent] at h; cases h)
                rw [show last'.agreed = last.agreed from rfl, hlc, hto_snoc,
                  awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
                    ⟨none, none, .entry ent⟩ rfl]
                exact hmatch0.syn_recv_listen_carried hsr hop hftw
              agreed_scaling_sync := fun hft hne => by rw [hproto_eq]; exact hmatch0.agreed_scaling_sync hft hne
              syn_unacked_syn_acks := fun hft0 hu0 hns0 => by rw [hproto_eq]; exact hmatch0.syn_unacked_syn_acks hft0 hu0 hns0
              syn_ack_ts_offer := syn_ack_ts_offer_of_append hmatch0 rfl rfl rfl rfl (by rw [hproto_eq]) (by rw [hproto_eq]) ⟨_, hent_eq⟩
              stream_closed := hmatch0.stream_closed.append_eq rfl hent_eq
                (by intro e he; rw [List.mem_singleton] at he; subst he
                    exact TcpLayerTopStreamClosed.quiet_of_dataUser hent_du)
              unacked_rx_le := unackedRxLe_congr hmatch0.unacked_rx_le rfl rfl rfl rfl hproto_eq
              agreed_sack_sync := fun hft hne htw => by rw [hproto_eq]; exact hmatch0.agreed_sack_sync hft hne htw
              repair_sack_sync := hmatch0.repair_sack_sync
              live_sync := fun hft => by
                obtain ⟨a1, a2⟩ := hmatch0.live_sync hft
                exact ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.1.trans a1,
                       fun hss => by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans (a2 hss)⟩
              state_sync := fun hft => by rw [hproto_eq]; exact hmatch0.state_sync hft
              fin_called_iff := fun hft => by
                rw [hlog_eq, hlog0, hmeta.2.2.2.2.2.2.2.2.2.1]; exact hmatch0.fin_called_iff hft
              fin_sent_iff := fun hft => by rw [hproto_eq]; exact hmatch0.fin_sent_iff hft
              snd_sync := fun hft hlt => by rw [hproto_eq]; exact hmatch0.snd_sync hft hlt
              unsent_syn_no_syns := fun hft heq => by rw [hproto_eq]; exact hmatch0.unsent_syn_no_syns hft heq
              rcv_sync := fun hft hne => by rw [hproto_eq]; exact hmatch0.rcv_sync hft hne
              rx_ack_window_sync := fun hft => by rw [hproto_eq]; exact hmatch0.rx_ack_window_sync hft
              rx_urgent_sync := fun hft hne hnf => by
                rw [hproto_eq, hent_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_sync hft hne hnf
              early_above_next := fun hft => hmatch0.early_above_next hft
              rx_urgent_floor := fun hft hne hnf => by
                rw [hproto_eq, hent_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_floor hft hne hnf
              agreed_sync := fun hft hne => by rw [hproto_eq]; exact hmatch0.agreed_sync hft hne
              our_syns_ws := by rw [hproto_eq]; exact hmatch0.our_syns_ws
              ts_sync := fun hft hon => by
                obtain ⟨p1, p2, p3, p4, p5, p6, ptc⟩ := hmatch0.ts_sync hft hon
                rw [hproto_eq]
                refine ⟨p1, p2, Nat.le_trans p3 hnow_mono, p4, p5, p6, fun tc htc => ?_⟩
                obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ptc tc htc
                exact ⟨t1, t2, t3, fun hf => Nat.lt_of_lt_of_le (t4 hf) (Nat.sub_le_sub_right hnow_mono _), t5, t6⟩
              settings_sync := hsync_set
              cong_sync := hsync_cong
              cubic_sync := by
                unfold rowCubicSync
                rw [hproto_eq, hent_eq, cubicCaBounds_snoc_quiet _ _ ent
                  (fun _ _ h => by dsimp only [ent] at h; cases h)
                  (fun _ _ h => by dsimp only [ent] at h; cases h)
                  (fun _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.cubic_sync
              ecn_sync := hsync_ecn
              owed_sync := fun hft => by rw [hproto_eq]; exact hmatch0.owed_sync hft
              syn_ack_peer_sync := fun hft hst huna => by rw [hproto_eq]; exact hmatch0.syn_ack_peer_sync hft hst huna
              ecn_setup_syn_ack := fun hft hecn huna => by rw [hproto_eq]; exact hmatch0.ecn_setup_syn_ack hft hecn huna
              urgent_sync := fun hft => by
                rw [hent_eq, hproto_eq, urgentEndOffset_snoc_refused]; exact hmatch0.urgent_sync hft
              alive_sync := fun hft => by rw [hproto_eq]; exact hmatch0.alive_sync hft
              ack_owed_read := fun hft hne hao h0 hno => by
                rw [hproto_eq] at h0 hno
                rw [hent_eq]
                exact readSinceAck_append (by simp [AckSend, ent]) (hmatch0.ack_owed_read hft hne hao h0 hno)
              ack_allowance_sync := fun hft hne => by rw [hproto_eq]; exact hmatch0.ack_allowance_sync hft hne
              probe_at_sync := fun hft hntw => by rw [hproto_eq]; exact hmatch0.probe_at_sync hft hntw
              retrans_sync := fun hft hlt => by
                have hlt0 : row.send.una.val < row.send.max.val := hlt
                have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
                have hss := hmatch0.snd_sync hft (by have := hfw.2.1; omega)
                have hout : outstanding (sndState last.agreed last.proto) (UInt32.ofNat row.send.una.val) = true :=
                  outstanding_una_true _ _ _ (by rw [hss.1]; rfl) hss.2.1 hss.2.2.1 hlt0 (span_of_room hfw.2.2.2.2.2.1)
                obtain ⟨r1, r2, r3, r4⟩ := hmatch0.retrans_sync hft hlt0
                rw [hent_eq, hrr.1 _ hout, hrr.2.1 _ hout]
                refine ⟨r1, r2, r3, fun hrad hrep => ?_⟩
                have hrep0 : reportsOn tcpEndpointConfig (entries last.log) = true := by
                  have h1 := hmeta.2.2.1; rw [entries_snoc_entry] at h1; exact h1.symm.trans hrep
                obtain ⟨k, tk, hsame, hreach, hk⟩ := r4 hrad hrep0
                have hkl : k < (entries last.log).length := hsame.elim (·.1) (·.1)
                refine ⟨k, tk, TcpLayerTopFrame.sameR1Stall_snoc_dataUser hent_du (hrr.2.2.1 _ k hout)
                  (fun _ => hrr.1 _ hout) hsame, ?_, by rw [List.getElem?_append_left hkl]; exact hk⟩
                rw [List.take_append_of_le_length (Nat.le_of_lt hkl)]; exact hreach
              rto_sync := fun hft => by rw [hent_eq, hrr.2.2.2.1]; exact hmatch0.rto_sync hft
              retrans_timer_ge_lastSend := fun hft hne hlt t0 r0 hls => by
                rw [hent_eq, hrr.2.2.2.2] at hls
                exact hmatch0.retrans_timer_ge_lastSend hft hne hlt t0 r0 hls
              last_send_rto := fun hft he y t0 r0 hout hls => by
                rw [hent_eq, hrr.2.2.2.2] at hls
                rw [hproto_eq] at he hout
                rw [hent_eq, hrr.2.2.2.1]
                exact hmatch0.last_send_rto hft he y t0 r0 hout hls
              karn_sync := hsync_karn
              sent_before := fun hft => by rw [hproto_eq]; exact hmatch0.sent_before hft
              written_eq := fun hft => by
                rw [hent_eq, written_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h),
                    sentNew_snoc_dataUser _ _ hent_du]
                exact hmatch0.written_eq hft
              send_buf_bytes := fun hft => by
                rw [hent_eq, sendStream_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.send_buf_bytes hft
              recv_buf_bytes := fun hft hne => by
                rw [hent_eq, hproto_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.recv_buf_bytes hft hne
              recv_early_bytes := fun hft hne => by rw [hproto_eq]; exact hmatch0.recv_early_bytes hft hne }
          obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
            live_dataUser_step_invs (hr_isn := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
              (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
              hrel.clock_inv hrel.host_queue hicmp hreads hrows hnb hdue
              now now1 nm row row0' init last ent hent_du hnow1_val rfl hslot hg hcl hsplit_c hmatch0
              h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
              h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (fun x => by rw [hrow'_eq]; exact x) (fun x => by rw [hrow'_eq]; exact x)
              (fun x => by rw [hrow'_eq]; exact x)
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by rw [hrow'_eq]) (by rw [hrow'_eq])
              (by
                rw [hrow'_eq]
                obtain ⟨d1, d2, d3, d4, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
                exact ⟨d1, d2, d3, d4⟩)
              (by rw [hrow'_eq]; exact hnb.rtt_min_floor nm.row row hslot)
              (by rw [hrow'_eq])
              (fun x => Or.inl (by rw [hrow'_eq] at x; exact x))
              (by rw [hrow'_eq]; exact hrows.cold_mask_sound nm.row row hslot)
              (by rw [hrow'_eq]; exact hrows.rx_shift_eq nm.row row hslot)
              (by rw [hrow'_eq])
              (by rw [hrow'_eq]; exact hrows.pre_sync_clean nm.row row hslot)
              (by rw [hrow'_eq]; exact hrows.est_recv_fin nm.row row hslot)
              (by rw [hrow'_eq]; exact hrows.send_max_le_buf nm.row row hslot)
              htr_ok hmatch' (by
                rw [hrow'_eq]
                refine ⟨hwf0.1, hwf0.2.1, hwf0.2.2.1, hwf0.2.2.2.1, hwf0.2.2.2.2.1, hwf0.2.2.2.2.2.1,
                  hwf0.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.1,
                  hwf0.2.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  fun hst => ⟨(hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).1, hgen_pos⟩,
                  fun hft => ?_⟩
                have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
                exact ⟨hfw.1, hfw.2.1, hfw.2.2.1, hfw.2.2.2.1, hfw.2.2.2.2.1, hfw.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.imp id (fun h => Nat.le_trans h hnow_mono),
                  hgen_pos⟩)
          obtain ⟨hkept', hat'⟩ := kept_snoc_call_refused hrel.kept t q (tcpNameId nm)
            (.send (tcpOcts data.val) urgent false) te why out hwhy_m hask_send hallowed
          have hlogE : entries last'.log = entries last.log ++ [ent] := by
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            rw [hlog_eq, entries_snoc_entry]
          have hproto' : last'.proto = last.proto := by
            change proj (entries last'.log) = proj (entries last.log)
            rw [hlogE]
            exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ hent_du
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv laws s2
                (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
            intro hrec
            refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
              (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
            intro old
            have hid' : slotRecordId nm.row row0' = tcpNameId nm := by
              rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (show row0'.generation = row.generation by rw [hrow'_eq])]; exact hrec_id
            rw [hrec_id, hsplit_c] at old
            have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) row0' L := by
              intro L hL
              subst hL
              exact old.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]; exact hnow_mono))
                (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (rxtEq := by rw [hrow'_eq]) (opened := by rw [hrow'_eq]) (persist := by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h => by rw [hrow'_eq]; exact h) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq (by rw [hrow'_eq])) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq])
                  (fun oldF => TcpLayerTopRowReads.synSent_of_same oldF (fun h0 => by rw [hrow'_eq]; exact h0) (fun h0 => by rw [hrow'_eq]; exact h0) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact o) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun b => by rw [hproto']; exact b) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send o (by rw [hrow'_eq]))
                    (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun h => by rw [hrow'_eq]; exact h) (fun h => by rw [hrow'_eq]; exact h)
                    (fun h => by rw [hrow'_eq]; exact h)
                    (fun _ h => by rw [hrow'_eq]; exact h))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) rfl hlogE
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq]; exact h)
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (fun old => TcpLayerTopRowReads.closingNoText_of_same old (by rw [hrow'_eq])
                    (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
            exact key _ (ite_eq_left hid')
          exact ⟨(.Refused te, out), s2, [ev], hcall_ok,
            ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
              hrel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; simp [ent] at equal)), hrel.no_rtt_cleared.appendCalls (NoRttClearLog.conn (by intro _ equal; simp [ent] at equal)),
              hrel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
            _, hreads', hrows', hnb', hdue', hrecs⟩
        | Ok u =>
          cases u
          have hans_eq : ans = .Taken := hres_ok rfl
          subst hans_eq
          obtain ⟨href_ok, hroom_ok, hlim_ok, hrow'_eq, hstart', hlen', hrb', hurg_f, hurg_t⟩ := hok_spec rfl
          rw [href] at href_ok
          obtain ⟨hfin_none, hst_ok⟩ := href_none.mp (TcpLayerArrive.ok_inj href_ok)
          have hft : HasFourTuple row.state := by
            rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] <;> simp [HasFourTuple]
          have hnot_cl : (entries last.log).any Entry.closeCall = false := by
            cases hc : (entries last.log).any Entry.closeCall
            · rfl
            · exact absurd hfin_none ((hmatch0.fin_called_iff hft).mpr hc)
          have hnot_lis : listening (entries last.log) = false := by
            rw [hmatch0.listening_eq]
            rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h]
          let ent : Entry Msg := .user t (.send (tcpOcts data.val) urgent false)
          have hent_du : IsDataUserEntry ent := Or.inl ⟨t, tcpOcts data.val, urgent, false, rfl⟩
          let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
          let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
          have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
            last.start.isReopened hent_du
          have htr_ok : ∀ net, network last.pair = some net →
              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
                last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened := by
            intro net hnet
            exact endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
              hmatch0.no_pending_obl hlast_time
              ⟨(hmatch0.live_sync hft).1, by show (entries last.log).any Entry.closeCall ≠ true; rw [hnot_cl]; simp, hnot_lis⟩
              hnot_cl trivial trivial
          -- Field projections from `hrow'_eq`
          have hr_state : row0'.state = row.state := by rw [hrow'_eq]
          have hr_gen : row0'.generation = row.generation := by rw [hrow'_eq]
          have hr_ends : row0'.ends = row.ends := by rw [hrow'_eq]
          have hr_bound : row0'.bound = row.bound := by rw [hrow'_eq]
          have hr_timers : row0'.timers = row.timers := by rw [hrow'_eq]
          have hr_reset : row0'.reset = row.reset := by rw [hrow'_eq]
          have hr_reports : row0'.reports = row.reports := by rw [hrow'_eq]
          have hr_now : row0'.now = now' := by rw [hrow'_eq]
          have hr_owes : row0'.owes = true := by rw [hrow'_eq]
          have hr_ack : row0'.ack_owed = row.ack_owed := by rw [hrow'_eq]
          have hr_iss : row0'.send.iss = row.send.iss := by rw [hrow'_eq]
          have hr_una : row0'.send.una = row.send.una := by rw [hrow'_eq]
          have hr_next : row0'.send.next = row.send.next := by rw [hrow'_eq]
          have hr_max : row0'.send.max = row.send.max := by rw [hrow'_eq]
          have hr_fin : row0'.send.fin = row.send.fin := by rw [hrow'_eq]
          have hr_recv : row0'.recv = row.recv := by rw [hrow'_eq]
          have hr_rbuf : row0'.recv_buffer = row.recv_buffer := by rw [hrow'_eq]
          have hr_early : row0'.early = row.early := by rw [hrow'_eq]
          have hr_rcold : row0'.recv_cold = row.recv_cold := by rw [hrow'_eq]
          have hr_agreed : row0'.agreed = row.agreed := by rw [hrow'_eq]
          have hr_rto : row0'.rtt.rto = row.rtt.rto := by rw [hrow'_eq]
          have hr_ts : textStart row0' = textStart row := by unfold textStart; rw [hr_una, hr_iss]
          have hmax_le_buf0 : row.send.max.val ≤ textStart row + row.send_buffer.len.val := by
            have hmb := hrows.send_max_le_buf nm.row row hslot hft
            rw [hfin_none] at hmb; simpa using hmb
          have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have hcold' : ColdMaskSound row0' :=
            user_send_data_cold_sound _ _ (bufLaw laws) row0 row0' data urgent (.Ok ())
              hwf0.2.1 hsd0 (hrows.cold_mask_sound nm.row row hslot)
          -- Prove `RowMatchesInc` for `(row0', last')`
          have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0' last' := by
            have hlog0 : last.log = last.carried ++ last.own := rfl
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            have hent_eq : entries last'.log = entries last.log ++ [ent] := by
              rw [hlog_eq, entries_snoc_entry]
            have hproto_eq : last'.proto = last.proto := by
              unfold Conn.proto; rw [hlog_eq]; exact hmeta.1
            have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn (tcpNameId nm) ⟨none, none, .entry ent⟩] := by
              rw [toHostLog_append]; rfl
            obtain ⟨hsync_set, hsync_cong, hsync_ecn, hsync_karn⟩ :=
              dataUser_preserves_sync (bufLaw laws) (runsLaw laws) hent_du hmatch0
                hr_state hr_ends hr_agreed
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_timers
                hr_una hr_max (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reports
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
            have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
            refine {
              in_names := by rw [hto_snoc, names_append]; exact List.mem_append_left _ hmatch0.in_names
              crossing_offers := by
                rw [hproto_eq]
                exact crossingOffers_of_same hmatch0.crossing_offers hr_state (by rw [hr_agreed])
                  rfl rfl rfl rfl rfl
              not_ended := by rw [hproto_eq]; exact hmatch0.not_ended
              not_awaiting_rst := by rw [hproto_eq]; exact hmatch0.not_awaiting_rst
              not_pending_abort := by rw [hproto_eq]; exact hmatch0.not_pending_abort
              no_abort_call := by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.2.2.trans hmatch0.no_abort_call
              no_owed_rst := by rw [hproto_eq]; exact hmatch0.no_owed_rst
              no_pending_obl := by rw [hent_eq]; exact noPending_snoc_dataUser hent_du hmatch0.no_pending_obl
              path_room := by rw [hproto_eq]; exact hmatch0.path_room
              sent_le_now := fun t0 ht0 => by
                rw [hproto_eq]
                have ht0' : row0.now.val ≤ t0 := by
                  show now'.val ≤ t0; rw [← hr_now]; exact ht0
                exact (hmatch0.sent_le_now t0 (Nat.le_trans hnow_mono ht0')).trans
                  (hmatch0.sent_le_now row0'.now.val (by rw [hr_now]; exact hnow_mono)).symm
              pair_eq := fun _ => by rw [hr_ends]; exact hmatch0.pair_eq hft
              phase_eq := by
                rw [hproto_eq, hmatch0.phase_eq]
                unfold rowPhase; rw [hr_state, hr_iss, hr_max]
              listening_eq := by rw [hlog_eq, hr_state]; exact hmeta.2.2.2.2.2.2.1.trans hmatch0.listening_eq
              listen_sync := fun hst => by rw [hr_state] at hst; exact False.elim (by rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hst <;> cases hst)
              syn_sent_syns := fun hss => by
                rw [hproto_eq, hr_agreed, show TcpLayerUser.connSynTimestampOffer row0' = TcpLayerUser.connSynTimestampOffer row from by
                      rw [hrow'_eq]; rfl,
                    show row0'.ecn = row.ecn from by rw [hrow'_eq],
                    show row0'.recv_buffer = row.recv_buffer from by rw [hrow'_eq]]
                exact hmatch0.syn_sent_syns (hr_state ▸ hss)
              syn_recv_passive := fun hsr => by
                rw [hproto_eq, show row0'.opened = row.opened from by rw [hrow'_eq],
                    show row0'.reopen = row.reopen from by rw [hrow'_eq]]
                exact hmatch0.syn_recv_passive (hr_state ▸ hsr)
              syn_recv_reopened := fun hsr hre => by
                rw [show row0'.reopen = row.reopen from by rw [hrow'_eq]]
                exact hmatch0.syn_recv_reopened (hr_state ▸ hsr) hre
              syn_recv_not_resumed := fun hsr => hmatch0.syn_recv_not_resumed (hr_state ▸ hsr)
              syn_recv_crossing_offer := by
                rw [hproto_eq]
                exact TcpLayerTopInv.synRecvCrossingOffer_of_same hmatch0.syn_recv_crossing_offer hr_state
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) rfl
              syn_recv_listen_carried := fun hsr hop hftw => by
                have hsr0 : row.state = .SynReceived := hr_state ▸ hsr
                have hph_snoc : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
                  rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
                  show phase last.agreed last.proto ≠ .start
                  rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr0]; dsimp only; decide
                have hlc : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
                  rw [hlog_eq]
                  exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by dsimp only [ent] at h; cases h; rfl)
                rw [show last'.agreed = last.agreed from rfl, hlc, hr_bound, hr_ends, hto_snoc,
                  awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
                    ⟨none, none, .entry ent⟩ rfl]
                exact hmatch0.syn_recv_listen_carried hsr0
                  (by rw [← show row0'.opened = row.opened from by rw [hrow'_eq]]; exact hop)
                  (by rw [← show row0'.reopen = row.reopen from by rw [hrow'_eq]]; exact hftw)
              agreed_scaling_sync := fun _ hne => by
                rw [hproto_eq, hr_agreed]; exact hmatch0.agreed_scaling_sync hft (hr_state ▸ hne)
              agreed_sack_sync := fun _ hne htw => by
                rw [hproto_eq, hr_agreed]
                exact hmatch0.agreed_sack_sync hft (hr_state ▸ hne) (hr_state ▸ htw)
              repair_sack_sync := fun _ => by
                rw [hr_agreed, show row0'.congestion.repair = row.congestion.repair from by rw [hrow'_eq]]
                exact hmatch0.repair_sack_sync hft
              live_sync := fun _ => by
                obtain ⟨a1, a2⟩ := hmatch0.live_sync hft
                exact ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.2.1.trans a1,
                       fun hss => by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans (a2 (hr_state ▸ hss))⟩
              state_sync := fun _ => by rw [hproto_eq, hr_state]; exact hmatch0.state_sync hft
              fin_called_iff := fun _ => by
                rw [hlog_eq, hlog0, hr_fin, hmeta.2.2.2.2.2.2.2.2.2.1]; exact hmatch0.fin_called_iff hft
              fin_in_closing := fun hc => by rw [hr_state] at hc; rw [hr_fin]; exact hmatch0.fin_in_closing hc
              fin_sent_iff := fun _ => by rw [hproto_eq, hr_fin]; exact hmatch0.fin_sent_iff hft
              snd_sync := fun _ hlt => by
                rw [hproto_eq, hr_state, hr_iss, hr_una, hr_max,
                    show row0'.send.max_window = row.send.max_window from by rw [hrow'_eq],
                    show row0'.send.wl1 = row.send.wl1 from by rw [hrow'_eq],
                    show row0'.send.wl2 = row.send.wl2 from by rw [hrow'_eq],
                    show row0'.send.window = row.send.window from by rw [hrow'_eq],
                    show row0'.recv.irs = row.recv.irs from by rw [hrow'_eq]]
                exact hmatch0.snd_sync hft (by rw [hr_iss, hr_max] at hlt; exact hlt)
              unsent_syn_no_syns := fun _ heq => by
                rw [hproto_eq, show row0'.send.max_window = row.send.max_window from by rw [hrow'_eq],
                    show row0'.send.wl1 = row.send.wl1 from by rw [hrow'_eq],
                    show row0'.send.wl2 = row.send.wl2 from by rw [hrow'_eq],
                    show row0'.recv.irs = row.recv.irs from by rw [hrow'_eq], hr_iss]
                exact hmatch0.unsent_syn_no_syns hft (by rw [hr_iss, hr_max] at heq; exact heq)
              rcv_sync := fun _ hne => by
                rw [hproto_eq]
                simpa only [keptPeerFin, hr_recv, hr_early, hr_rcold] using
                  hmatch0.rcv_sync hft (hr_state ▸ hne)
              rx_ack_window_sync := fun _ => by
                rw [hproto_eq, show row0'.has_rx_ack_window = row.has_rx_ack_window from by rw [hrow'_eq],
                    show row0'.last_rx_ack_window = row.last_rx_ack_window from by rw [hrow'_eq]]
                exact hmatch0.rx_ack_window_sync hft
              rx_urgent_sync := fun _ hne hnf => by
                rw [hproto_eq, hent_eq, hr_recv, hr_rcold,
                    receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_sync hft (hr_state ▸ hne) (hr_recv ▸ hnf)
              early_above_next := fun _ => by
                rw [hr_recv, hr_early]; exact hmatch0.early_above_next hft
              kept_fin_backed := fun _ => by
                simpa only [keptPeerFin, hr_recv, hr_early, hr_rcold] using hmatch0.kept_fin_backed hft
              rx_urgent_floor := fun _ hne hnf => by
                rw [hproto_eq, hent_eq, hr_recv, hr_rcold,
                    receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.rx_urgent_floor hft (hr_state ▸ hne) (hr_recv ▸ hnf)
              agreed_sync := fun _ hne => by
                rw [hproto_eq, hr_agreed, hr_ends]; exact hmatch0.agreed_sync hft (hr_state ▸ hne)
              our_syns_ws := by rw [hproto_eq]; exact hmatch0.our_syns_ws
              ts_sync := fun _ hon => by
                obtain ⟨p1, p2, p3, p4, p5, p6, ptc⟩ := hmatch0.ts_sync hft (hr_agreed ▸ hon)
                have htsb : row0'.send_cold.ts_bytes = row.send_cold.ts_bytes := by rw [hrow'_eq]
                have htsba : row0'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rw [hrow'_eq]
                rw [hproto_eq, htsb, htsba, hr_now]
                refine ⟨fun hne => p1 (hr_state ▸ hne), p2, Nat.le_trans p3 hnow_mono, p4, p5, p6, fun tc htc => ?_⟩
                obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ptc tc htc
                rw [hr_recv, hr_rcold,
                    show row0'.ts_recent = row.ts_recent from by rw [hrow'_eq],
                    show row0'.last_ack_sent = row.last_ack_sent from by rw [hrow'_eq]]
                exact ⟨t1, t2, t3, fun hf => Nat.lt_of_lt_of_le (t4 hf) (Nat.sub_le_sub_right hnow_mono _), t5, t6⟩
              settings_sync := hsync_set
              cong_sync := hsync_cong
              cubic_sync := by
                unfold rowCubicSync
                rw [hrow'_eq, hproto_eq, hent_eq, cubicCaBounds_snoc_quiet _ _ ent
                  (fun _ _ h => by dsimp only [ent] at h; cases h)
                  (fun _ _ h => by dsimp only [ent] at h; cases h)
                  (fun _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.cubic_sync
              ecn_sync := hsync_ecn
              owed_sync := fun _ => by
                rw [hproto_eq, hr_ack, hr_recv, hr_next, hr_iss]
                exact hmatch0.owed_sync hft
              receive_mss_ok := fun hft' => by
                rw [hr_agreed]
                exact hmatch0.receive_mss_ok (hr_state ▸ hft')
              early_fin_below_edge := fun _ hrf => by
                simpa only [hr_recv, hr_rcold, hr_state] using
                  hmatch0.early_fin_below_edge hft (hr_recv ▸ hrf)
              syn_sent_edge := fun hss => by rw [hrow'_eq]; exact hmatch0.syn_sent_edge (hr_state ▸ hss)
              syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_same hmatch0 hr_state (by rw [hr_agreed]) (by rw [hproto_eq])
              syn_unacked_fin_sent := fun _ _ hfw => by
                have hfw0 : row0.incarnation.state = .FinWait1 ∨ row0.incarnation.state = .Closing := by
                  change row.state = .FinWait1 ∨ row.state = .Closing
                  rwa [hr_state] at hfw
                rcases hst_ok with h | h | h | h <;> rw [h] at hfw0 <;> rcases hfw0 with h0 | h0 <;> cases h0
              syn_unacked_syn_acks := fun _ hu hns hnc s hs => by
                rw [hproto_eq] at hnc hs
                rw [hr_una, hr_iss] at hu
                rw [hr_state] at hns
                rw [hr_agreed]
                exact hmatch0.syn_unacked_syn_acks hft hu hns hnc s hs
              syn_ack_ts_offer := syn_ack_ts_offer_of_append hmatch0 hr_state (by rw [hr_agreed]) hr_una hr_iss
                (by rw [hproto_eq]) (by rw [hproto_eq]) ⟨_, hent_eq⟩
              stream_closed := hmatch0.stream_closed.append_eq rfl hent_eq
                (by intro e he; rw [List.mem_singleton] at he; subst he
                    exact TcpLayerTopStreamClosed.quiet_of_dataUser hent_du)
              unacked_rx_le := unackedRxLe_congr hmatch0.unacked_rx_le hr_state (by rw [hr_recv]) (by rw [hr_recv]) rfl hproto_eq
              syn_unacked_no_text := fun _ _ hfw => by
                have hfw0 : row0.incarnation.state = .FinWait1 := by
                  change row.state = .FinWait1
                  rwa [hr_state] at hfw
                rcases hst_ok with h | h | h | h <;> rw [h] at hfw0 <;> cases hfw0
              syn_ack_peer_sync := fun _ hst huna => by
                rw [hproto_eq, hr_recv]
                exact hmatch0.syn_ack_peer_sync hft (hr_state ▸ hst) (by rw [← hr_una, ← hr_iss]; exact huna)
              ecn_setup_syn_ack := fun _ hecn huna => by
                rw [hproto_eq]
                exact hmatch0.ecn_setup_syn_ack hft (hr_agreed ▸ hecn) (by rw [← hr_una, ← hr_iss]; exact huna)
              urgent_sync := fun _ => by
                rw [hent_eq, hproto_eq, urgentEndOffset_snoc_send, hr_iss]
                cases urgent with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨hsc_eq, -⟩ := hurg_f rfl
                  rw [show row0'.send_cold = row.send_cold from hsc_eq]
                  exact hmatch0.urgent_sync hft
                | true =>
                  simp only [↓reduceIte]
                  obtain ⟨hua, hurg_val⟩ := hurg_t rfl
                  have hsb := (hmatch0.send_buf_bytes hft).1
                  rw [hfin_none] at hsb; simp only [Nat.sub_zero] at hsb
                  have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
                  have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
                  have hok_tr := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
                  obtain ⟨net0, _, _, htr0⟩ := hok_tr
                  have hack_eq := ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
                    (config := config) (key := key) htr0 hmatch0 hft (Or.inl hfin_none)
                    hfw.2.1 (Nat.le_trans hfw.2.2.1 hfw.2.2.2.1) (span_of_room hfw.2.2.2.2.2.1) hmax_le_buf0
                  have hu64_max : U64.max = 2 ^ 64 - 1 := by simp [U64.max_def, U64.numBits]
                  have hmax_us : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max, U64.max_def, U64.numBits]
                  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
                  have hmax_lt : row.send.max.val < seq.LIMIT.val := hfw.2.2.2.2.1
                  have hbuf_le : row0'.send_buffer.len.val ≤ Usize.max / 2 :=
                    Nat.le_trans hwf_sbuf'.2.1 hwf_sbuf'.1
                  have husize_le : Usize.max ≤ U64.max := usize_max_le_u64_max
                  have hts_sat : (if row0.send.una >= core.num.U64.saturating_add row0.send.iss 1#u64
                      then row0.send.una else core.num.U64.saturating_add row0.send.iss 1#u64).val =
                      textStart row := by
                    have hs1 : (core.num.U64.saturating_add row0.send.iss 1#u64).val = row.send.iss.val + 1 := by
                      rw [core.num.U64.saturating_add_val_eq]
                      have h1v : (1#u64).val = 1 := rfl
                      have hiss0 : row0.send.iss = row.send.iss := rfl
                      have := hfw.2.1; have := hfw.2.2.1; have := hfw.2.2.2.1
                      rw [hmax_us, hiss0]; omega
                    unfold textStart
                    by_cases hge : row0.send.una >= core.num.U64.saturating_add row0.send.iss 1#u64
                    · have hgev : (core.num.U64.saturating_add row0.send.iss 1#u64).val ≤ row.send.una.val := hge
                      simp only [hge, ↓reduceIte]; show row.send.una.val = _; omega
                    · have hltv : row.send.una.val < (core.num.U64.saturating_add row0.send.iss 1#u64).val := by
                        have : ¬ (core.num.U64.saturating_add row0.send.iss 1#u64).val ≤ row.send.una.val := hge; omega
                      simp only [hge, ↓reduceIte, hs1]; omega
                  have hcast_len : (UScalar.cast .U64 row0'.send_buffer.len).val = row0'.send_buffer.len.val := by
                    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hurg_eq : row0'.send_cold.urgent.val = textStart row + row0'.send_buffer.len.val := by
                    rw [hurg_val, core.num.U64.saturating_add_val_eq, hts_sat, hcast_len]
                    have hts_le : textStart row ≤ row.send.max.val + 1 := by
                      unfold textStart; have := hfw.2.1; have := hfw.2.2.1; have := hfw.2.2.2.1; omega
                    rw [hmax_us]; omega
                  have hts_ge : row.send.iss.val + 1 ≤ textStart row := by unfold textStart; omega
                  refine ⟨fun _ => by rw [hurg_eq, hwr_eq, hsb, tcpOcts_length]; omega, ?_⟩
                  rw [hua, decide_eq_true_eq, hack_eq, hwr_eq, hsb, tcpOcts_length]
                  omega
              alive_sync := fun _ => by
                rw [hproto_eq, hr_state, show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq],
                    show row0'.idle = row.idle from by rw [hrow'_eq],
                    show row0'.last_heard = row.last_heard from by rw [hrow'_eq],
                    show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq],
                    show row0'.send.window = row.send.window from by rw [hrow'_eq],
                    show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
                    show row0'.last_keep_alive = row.last_keep_alive from by rw [hrow'_eq]]
                exact hmatch0.alive_sync hft
              ack_owed_read := fun _ hne hao h0 hno => by
                rw [hr_ack] at hao
                rw [hproto_eq] at h0 hno
                rw [hent_eq]
                exact readSinceAck_append (by simp [AckSend, ent]) (hmatch0.ack_owed_read hft (hr_state ▸ hne) hao h0 hno)
              ack_allowance_sync := fun _ hne => by
                dsimp only [OfferOpens]
                rw [hproto_eq, hr_recv, hr_rbuf, hr_ack, hr_agreed]
                exact hmatch0.ack_allowance_sync hft (hr_state ▸ hne)
              ack_timer_unacked := fun _ hne hack => by
                rw [hr_recv]
                exact hmatch0.ack_timer_unacked hft (hr_state ▸ hne) (by rwa [hr_timers] at hack)
              syn_probe_unanswered := fun _ hsyn => by
                rw [show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq]]
                rw [hr_una, hr_iss] at hsyn
                exact hmatch0.syn_probe_unanswered hft hsyn
              tw_una_max := fun htw => by
                rw [hr_una, hr_max]
                exact hmatch0.tw_una_max (by rw [← hr_state]; exact htw)
              tw_probe_clear := fun htw => by
                have kept : row0'.keep_alive_owed = row.keep_alive_owed := by rw [hrow'_eq]
                exact kept.trans (hmatch0.tw_probe_clear (hr_state ▸ htw))
              tw_retransmit_clear := fun htw => by
                rw [hr_timers]; exact hmatch0.tw_retransmit_clear (hr_state ▸ htw)
              settings_reads := by
                obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings last.agreed last'.agreed
                  last.start.isReopened last'.start.isReopened (entries last.log) [ent]
                  (by simp [ent, Entry.setting, UserCall.isSetting])
                have same : row0'.settings = row.settings := by rw [hrow'_eq]
                rw [hent_eq, e1, e2, e3, same]
                exact hmatch0.settings_reads
              probe_at_sync := TcpLayerTopFrame.probeAt_keep hmatch0.probe_at_sync hr_state (by rw [hrow'_eq]) hr_una
                (by rw [hr_max]) (fun hl => by rw [hproto_eq]; exact hl)
              retrans_sync := fun _ hlt => by
                have hlt0 : row.send.una.val < row.send.max.val := by rw [hr_una, hr_max] at hlt; exact hlt
                have hss := hmatch0.snd_sync hft (by have := hfw.2.1; omega)
                have hout : outstanding (sndState last.agreed last.proto) (UInt32.ofNat row.send.una.val) = true :=
                  outstanding_una_true _ _ _ (by rw [hss.1]; rfl) hss.2.1 hss.2.2.1 hlt0 (span_of_room hfw.2.2.2.2.2.1)
                obtain ⟨r1, r2, r3, r4⟩ := hmatch0.retrans_sync hft hlt0
                rw [hent_eq, hr_una, show row0'.retrans = row.retrans from by rw [hrow'_eq],
                    show row0'.idle = row.idle from by rw [hrow'_eq],
                    show row0'.outstanding_since = row.outstanding_since from by rw [hrow'_eq],
                    show row0'.send.window = row.send.window from by rw [hrow'_eq],
                    hrr.1 _ hout, hrr.2.1 _ hout]
                refine ⟨r1, r2, r3, fun hrad hrep => ?_⟩
                have hrep0 : reportsOn tcpEndpointConfig (entries last.log) = true := by
                  have h1 := hmeta.2.2.1; rw [entries_snoc_entry] at h1; exact h1.symm.trans hrep
                obtain ⟨k, tk, hsame, hreach, hk⟩ := r4 hrad hrep0
                have hkl : k < (entries last.log).length := hsame.elim (·.1) (·.1)
                refine ⟨k, tk, TcpLayerTopFrame.sameR1Stall_snoc_dataUser hent_du (hrr.2.2.1 _ k hout)
                  (fun _ => hrr.1 _ hout) hsame, ?_, by rw [List.getElem?_append_left hkl]; exact hk⟩
                rw [List.take_append_of_le_length (Nat.le_of_lt hkl)]; exact hreach
              rto_sync := fun _ => by
                rw [hent_eq, show row0'.rtt = row.rtt from by rw [hrow'_eq], hrr.2.2.2.1]
                exact hmatch0.rto_sync hft
              retrans_timer_ge_lastSend := fun _ hne hlt t0 r0 hls => by
                rw [hent_eq, hr_una, hrr.2.2.2.2] at hls
                rw [hr_timers] at hne ⊢
                exact hmatch0.retrans_timer_ge_lastSend hft hne (by rw [hr_una, hr_max] at hlt; exact hlt) t0 r0 hls
              last_send_rto := fun _ he y t0 r0 hout hls => by
                rw [hent_eq, hrr.2.2.2.2] at hls
                rw [hproto_eq] at he hout
                rw [hent_eq, hrr.2.2.2.1]
                exact hmatch0.last_send_rto hft he y t0 r0 hout hls
              karn_sync := hsync_karn
              sent_before := fun _ y hy_lo hy_hi => by
                rw [hproto_eq, hr_max]
                rw [hr_ts] at hy_lo hy_hi; rw [hr_una] at hy_hi
                by_cases hold : y < textStart row + row.send_buffer.len.val
                · exact hmatch0.sent_before hft y hy_lo (by omega)
                · have hge_max : row.send.max.val ≤ y := by omega
                  have hdec_f : decide (y < row.send.max.val) = false := by
                    rw [decide_eq_false_iff_not]; omega
                  rw [hdec_f]
                  have hok := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
                  obtain ⟨net0, _, _, htr0⟩ := hok
                  have hv0 := htr0.2.2.2.2.1
                  have hiss_or : (sndState last.agreed last.proto).iss = none ∨
                      ((sndState last.agreed last.proto).una = UInt32.ofNat row.send.una.val ∧
                       (sndState last.agreed last.proto).nxt = UInt32.ofNat row.send.max.val ∧
                       row.send.una.val ≤ row.send.max.val ∧
                       row.send.max.val - row.send.una.val ≤ 1073741826) := by
                    by_cases hlt_im : row.send.iss.val < row.send.max.val
                    · right
                      have hss := hmatch0.snd_sync hft hlt_im
                      exact ⟨hss.2.1, hss.2.2.1, by have := hfw.2.2.1; have := hfw.2.2.2.1; omega, (span_of_room hfw.2.2.2.2.2.1)⟩
                    · left
                      have heq_im : row.send.max.val = row.send.iss.val := by
                        have := hfw.2.1; have := hfw.2.2.1; have := hfw.2.2.2.1; omega
                      have hos_nil := (hmatch0.unsent_syn_no_syns hft heq_im).1
                      have hiss_none : ∀ p0, ourSyns p0 = [] → (sndState last.agreed p0).iss = none := by
                        intro p0
                        induction p0 using List.reverseRecOn with
                        | nil => intro _; rfl
                        | append_singleton pre ev0 ih =>
                          intro hos
                          have hos_pre : ourSyns pre = [] := by
                            unfold ourSyns txs at hos ⊢
                            rw [List.filterMap_append, List.map_append, List.filter_append] at hos
                            exact (List.append_eq_nil_iff.mp hos).1
                          have hpre_none := ih hos_pre
                          rw [sndState_snoc]; unfold sndStep
                          cases ev0 with
                          | sent tx0 =>
                            have hns : tx0.seg.isSyn = false := by
                              by_contra hs
                              have hs' : tx0.seg.isSyn = true := Bool.eq_true_of_not_eq_false hs
                              have hm : tx0.seg ∈ ourSyns (pre ++ [.sent tx0]) := by
                                unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
                                exact List.mem_append_right _ (by simp [Event.tx?, hs'])
                              rw [hos] at hm; cases hm
                            dsimp only; split_ifs with h1 h2 <;>
                              first | exact hpre_none | exact absurd h2 (by rw [hns]; decide) | (rw [hpre_none]; exact hpre_none)
                          | received _ => dsimp only; simp [hpre_none]
                          | _ => exact hpre_none
                      exact hiss_none last.proto hos_nil
                  exact sentBefore_false_of_ge_max hv0 hiss_or hge_max (by omega)
              written_eq := fun _ => by
                have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
                rw [hent_eq, written_snoc_send, sentNew_snoc_dataUser _ _ hent_du,
                    show last'.agreed = last.agreed from rfl,
                    tcpOcts_length, hr_ts, hr_max, hlen_eq, hmatch0.written_eq hft]
                omega
              send_buf_bytes := fun _ => by
                have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
                rw [hent_eq, sendStream_snoc_send, hr_ts, hr_iss, hr_una, hr_fin]
                obtain ⟨hs_len, hs_at⟩ := hmatch0.send_buf_bytes hft
                refine ⟨by rw [List.length_append, tcpOcts_length, hs_len, hlen_eq]; omega, fun k hk => ?_⟩
                rw [hlen_eq] at hk
                have hpos' : 0 < ((bufLaw laws).view row0'.send_buffer.storage).length := by have := hwf_sbuf'.2.1; omega
                have hrb'_len : (ringBytes (bufLaw laws) row0'.send_buffer).length = row0'.send_buffer.len.val :=
                  ringSlice_length _ _ _ hpos'
                by_cases hk0 : k < row.send_buffer.len.val
                · have hpos0 : 0 < ((bufLaw laws).view row.send_buffer.storage).length := by have := hwf0.2.1.2.1; omega
                  have hrb0_len : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val :=
                    ringSlice_length _ _ _ hpos0
                  rw [List.getElem?_append_left (by rw [hs_len]; omega), hs_at k hk0]
                  congr 1
                  have h1 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row0'.send_buffer hwf_sbuf' (by rw [hlen_eq]; omega)
                  have h2 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.send_buffer hwf0.2.1 hk0
                  have hget : (ringBytes (bufLaw laws) row0'.send_buffer)[k]? = (ringBytes (bufLaw laws) row.send_buffer)[k]? := by
                    rw [hrb', List.getElem?_append_left (by rw [hrb0_len]; exact hk0)]
                  rw [← h1.2, ← h2.2,
                      tcpOcts_getD _ _ (by rw [hrb0_len]; exact hk0),
                      tcpOcts_getD _ _ (by rw [hrb'_len, hlen_eq]; omega),
                      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
                · have hge0 : row.send_buffer.len.val ≤ k := by omega
                  have hdk : k - row.send_buffer.len.val < data.val.length := by omega
                  have hrb0_len : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val := by
                    by_cases hcap0 : ((bufLaw laws).view row.send_buffer.storage).length = 0
                    · have := hwf0.2.1.2.2.2 hcap0; rw [this.2]; simp [ringBytes, ringSlice, hcap0]
                    · exact ringSlice_length _ _ _ (Nat.pos_of_ne_zero hcap0)
                  rw [hfin_none] at hs_len ⊢
                  simp only [Nat.sub_zero] at hs_len ⊢
                  rw [List.getElem?_append_right (by rw [hs_len]; omega)]
                  have hidx : (textStart row - (row.send.iss.val + 1) + k) -
                      (sendStream (entries last.log)).length = k - row.send_buffer.len.val := by
                    rw [hs_len]; omega
                  rw [hidx]
                  have h1 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row0'.send_buffer hwf_sbuf' (by rw [hlen_eq]; omega)
                  rw [← h1.2, tcpOcts_getD _ _ (by rw [hrb'_len, hlen_eq]; omega),
                      List.getD_eq_getElem?_getD, hrb', List.getElem?_append_right (by rw [hrb0_len]; exact hge0),
                      hrb0_len, List.getElem?_eq_getElem hdk]
                  simp [tcpOcts, List.getElem?_map, List.getElem?_eq_getElem hdk]
              recv_buf_bytes := fun _ hne => by
                rw [hent_eq, hproto_eq, hr_recv, hr_rbuf, hr_rcold, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
                exact hmatch0.recv_buf_bytes hft (hr_state ▸ hne)
              recv_early_bytes := fun _ hne => by
                rw [hproto_eq, hr_recv, hr_rbuf, hr_early]; exact hmatch0.recv_early_bytes hft (hr_state ▸ hne) }
          obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
            live_dataUser_step_invs (hr_isn := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
              (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
              hrel.clock_inv hrel.host_queue hicmp hreads hrows hnb hdue
              now now1 nm row row0' init last ent hent_du hnow1_val rfl hslot hg hcl hsplit_c hmatch0
              h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
              h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq])
              hr_state hr_gen hr_ends hr_bound hr_agreed (by rw [hrow'_eq]) hr_timers
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reset hr_reports
              (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_now hdef'
              (fun _ => hr_owes) (fun x => by rw [hr_ack]; exact x)
              (fun hel => by
                unfold IdleEligibleOrUserTimeoutActive at hel ⊢
                rw [show row0'.idle = row.idle from by rw [hrow'_eq],
                    show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                    show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                    show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
                    hr_state, hr_max, hr_una, hr_iss,
                    show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
                    show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
                    show row0'.send.window = row.send.window from by rw [hrow'_eq],
                    show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
                    show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq]]
                exact hel)
              hr_iss hr_una hr_next hr_max hr_fin hr_rto
              (by
                obtain ⟨e1, e1b, e2, e3, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
                refine ⟨by rw [hr_timers, show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                    show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq]]; exact e1,
                  fun hka => by rw [show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e1b (by rw [← show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hka),
                  fun hoff => by rw [show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
                    show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
                    show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e2 (by rw [← show row0'.idle = row.idle from by rw [hrow'_eq]]; exact hoff),
                  fun hon => ?_⟩
                obtain ⟨ek, eu⟩ := e3 (by rw [← show row0'.idle = row.idle from by rw [hrow'_eq]]; exact hon)
                refine ⟨?_, ?_⟩
                · unfold keepAliveDeadline at ek ⊢
                  rw [show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq], hr_state,
                      show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
                      show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq], hr_max, hr_una,
                      show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq],
                      show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq], hr_rto,
                      show row0'.last_keep_alive = row.last_keep_alive from by rw [hrow'_eq]]; exact ek
                · unfold userTimeoutDeadline at eu ⊢
                  rw [show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq], hr_state,
                      show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
                      show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
                      show row0'.send.window = row.send.window from by rw [hrow'_eq], hr_iss, hr_una, hr_max,
                      show row0'.outstanding_since = row.outstanding_since from by rw [hrow'_eq],
                      show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                      show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq],
                      show row0'.last_heard = row.last_heard from by rw [hrow'_eq],
                      show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_rto]; exact eu)
              (by rw [show row0'.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hnb.rtt_min_floor nm.row row hslot)
              (by rw [hlen', show row0.send_buffer.len = row.send_buffer.len from rfl]; omega)
              (fun _ => Or.inr hr_owes) hcold'
              (by rw [hr_rbuf]; exact hrows.rx_shift_eq nm.row row hslot)
              (by rw [hr_rbuf])
              (by
                rw [hr_state, hr_fin, hr_recv, hr_rbuf, hr_early, hr_agreed, hr_max, hr_iss]
                exact hrows.pre_sync_clean nm.row row hslot)
              (by rw [hr_state, hr_recv]; exact hrows.est_recv_fin nm.row row hslot)
              (fun _ => by rw [hr_max, hr_ts, hr_fin, hfin_none, hlen', show row0.send_buffer.len = row.send_buffer.len from rfl]; simp; omega)
              htr_ok hmatch' (by
                refine ⟨by rw [hr_rbuf]; exact hwf0.1, hwf_sbuf',
                  by rw [hr_rbuf]; exact hwf0.2.2.1,
                  by rw [hscap']; exact hwf0.2.2.2.1,
                  by rw [hr_early]; exact hwf0.2.2.2.2.1,
                  by rw [show row0'.sacked = row.sacked from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.1,
                  by
                    have hsack_eq : row0'.sacked = row.sacked := by rw [hrow'_eq]
                    unfold TcpLayerSackInv.SackBoardInv
                    rw [hsack_eq, show row0'.incarnation.send.una = row.incarnation.send.una from hr_una,
                      show row0'.incarnation.send.max = row.incarnation.send.max from hr_max]
                    exact hwf0.2.2.2.2.2.2.1,
                  by rw [hr_early, hr_recv, hr_rbuf]; exact hwf0.2.2.2.2.2.2.2.1,
                  by rw [show row0'.ack_delay_ms = row.ack_delay_ms from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.1,
                  by rw [show row0'.challenge = row.challenge from by rw [hrow'_eq],
                      show row0'.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.2.1,
                  by rw [show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.2.2.1,
                  by rw [show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.1,
                  by rw [show row0'.idle = row.idle from by rw [hrow'_eq],
                         show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                         show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]
                     exact hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  fun hst => by rw [hr_state] at hst; exact absurd hst hcl,
                  fun hst => by rw [hr_state] at hst; exact False.elim (by rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hst <;> cases hst),
                  fun _ => ⟨by rw [hr_iss]; exact hfw.1,
                    by rw [hr_iss, hr_una]; exact hfw.2.1,
                    by rw [hr_una, hr_next]; exact hfw.2.2.1,
                    by rw [hr_next, hr_max]; exact hfw.2.2.2.1,
                    by rw [hr_max]; exact hfw.2.2.2.2.1,
                    ⟨by rw [hr_max, hr_una, hr_fin]; exact hfw.2.2.2.2.2.1.1, by
                      -- SEND succeeded only below `Conn::send_past_limit`: the queue ends within its
                      -- capacity of SND.UNA + 1, and `isnRoom` is at most CYCLE.
                      have hlim' : row.send.una.val + ((bufLaw laws).view row.send_buffer.storage).length + 4 +
                          seq.CYCLE.val < seq.LIMIT.val := hlim_ok
                      have hroom' : data.length ≤
                          ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val := hroom_ok
                      have hiu : row.send.iss.val ≤ row.send.una.val := hfw.2.1
                      have hlc : row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length :=
                        hwf0.2.1.2.1
                      have hcy := isnRoom_le row0'
                      unfold sendEnd textStart
                      rw [hr_iss, hr_una, hr_fin, hfin_none, hlen',
                        show row0.send_buffer.len = row.send_buffer.len from rfl]
                      dsimp only
                      omega⟩,
                    by rw [show row0'.send.window = row.send.window from by rw [hrow'_eq]]; exact hfw.2.2.2.2.2.2.1,
                    by rw [show row0'.send.max_window = row.send.max_window from by rw [hrow'_eq]]; exact hfw.2.2.2.2.2.2.2.1,
                    by rw [hr_agreed]; exact hfw.2.2.2.2.2.2.2.2.1,
                    by rw [hr_agreed]; exact hfw.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_recv]; exact hfw.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_recv]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_recv]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_recv]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_recv, hr_agreed]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_recv]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row0'.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row0'.rtt = row.rtt from by rw [hrow'_eq]]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rto]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [hr_rto]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by rw [show row0'.retrans = row.retrans from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by rw [show row0'.outstanding_since = row.outstanding_since from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by rw [show row0'.last_heard = row.last_heard from by rw [hrow'_eq], hr_now]
                       exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_mono,
                    by unfold TxChecksumAndMtuOk
                       rw [hr_ends, show row0'.tx_base_sum = row.tx_base_sum from by rw [hrow'_eq],
                           show row0'.tx_max_len = row.tx_max_len from by rw [hrow'_eq]]
                       exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row0'.congestion = row.congestion from by rw [hrow'_eq],
                           show row0'.cc = row.cc from by rw [hrow'_eq]]
                       exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    (fun at' hfin_s => by rw [hr_fin, hfin_none] at hfin_s; cases hfin_s),
                    by rw [hr_recv, hr_rbuf]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    by rw [show row0'.retrans = row.retrans from by rw [hrow'_eq], hr_now]
                       exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.imp id (fun h => Nat.le_trans h hnow_mono),
                    by rw [hr_gen]; exact hgen_pos⟩⟩)
          obtain ⟨hkept', hat'⟩ := kept_snoc_call_send hrel.kept t nm urgent data out out hallowed
          have hlogE : entries last'.log = entries last.log ++ [ent] := by
            have hlog_eq : last'.log = last.log ++ [.entry ent] := by
              unfold Conn.log; simp [last', List.append_assoc]
            rw [hlog_eq, entries_snoc_entry]
          have hproto' : last'.proto = last.proto := by
            change proj (entries last'.log) = proj (entries last.log)
            rw [hlogE]
            exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ hent_du
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv laws s2
                (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
            intro hrec
            refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
              (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
            intro old
            have hid' : slotRecordId nm.row row0' = tcpNameId nm := by
              rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (hr_gen)]; exact hrec_id
            rw [hrec_id, hsplit_c] at old
            have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) row0' L := by
              intro L hL
              subst hL
              exact old.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same (by rw [hrow'_eq]) (by rw [hrow'_eq])
                (by rw [hrow'_eq]; exact hnow_mono))
                (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser
                  (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (by rw [hrow'_eq]; exact id)
                    (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun _ => Or.inl hfin_none)
                    (fun b => by
                      rw [send_data_iw_kept _ _ (bufLaw laws) row0 row0' data urgent _ hwf0.2.1 hsd0]
                      exact b)
                    (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact fun a b => ⟨a, b⟩)
                    (TcpLayerTopRowIwCount.IwLogKept.rfl _) (by rw [hrow'_eq]; exact id))
                  (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (by rw [hrow'_eq]; exact id)
                    (by rw [hrow'_eq]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) (by rw [hrow'_eq]; exact id))
                  (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (rxtEq := by rw [hrow'_eq]) (advisedKept := fun _ a s => ⟨by rw [hrow'_eq] at a; exact a, by rw [hrow'_eq] at s; exact s⟩) (opened := by rw [hrow'_eq]) (persist := by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h h0 => h (hlim'.symm.trans h0)) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  ⟨by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq],
                   by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq],
                   by rw [hrow'_eq], by rw [hrow'_eq]⟩
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq])
                  (fun oldF => TcpLayerTopRowReads.synSent_of_same oldF (fun h0 => by rw [hrow'_eq]; exact h0) (fun h0 => by rw [hrow'_eq]; exact h0) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact o) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun b => by rw [hproto']; exact b) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun o => by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send o (by rw [hrow'_eq]))
                    (by rw [hrow'_eq]) (by rw [hrow'_eq])
                    (fun h => by rw [hrow'_eq]; exact h) (fun h => by rw [hrow'_eq]; exact h)
                    (fun h => by rw [hrow'_eq]; exact h)
                    (fun _ h => by rw [hrow'_eq]; exact h))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) rfl hlogE
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq]; exact h)
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) (by rw [hrow'_eq]) (by rw [hrow'_eq])
                  (fun _ => TcpLayerTopRowReads.closingNoText_of_not_closing (by
                    intro hcl; rw [hr_state] at hcl
                    rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hcl <;> cases hcl))
                  (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
            exact key _ (ite_eq_left hid')
          exact ⟨(.Taken, out), s2, [ev], hcall_ok,
            ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
              hrel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; simp [ent] at equal)), hrel.no_rtt_cleared.appendCalls (NoRttClearLog.conn (by intro _ equal; simp [ent] at equal)),
              hrel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
            _, hreads', hrows', hnb', hdue', hrecs⟩
    · -- Wrong generation -> `.Refused .ConnectionDoesNotExist`, row untouched!
      have ⟨hans, hrow'_same⟩ := hgen_ne hg
      subst hans
      have hrows_all : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
        intro i
        by_cases hi : i = nm.row
        · subst hi; rw [hrow'_same, hrow_s]
        · exact h2_other' i hi
      have ⟨hrel', hat', hot', hR', hRows', hNB', hDue'⟩ := tcpTopRel_snoc_hostRefused_with hrel
        hreads hrows hnb hdue now now1 q
        .ConnectionDoesNotExist .connectionDoesNotExist out (tcpNameId nm) hnow1_val trivial
        ⟨_, hask_send⟩ h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
        h2_cnt' (Or.inl hrows_all)
      exact ⟨(.Refused .ConnectionDoesNotExist, out), s2, _, hcall_ok, hrel', hat', hot',
        cs, hR', hRows', hNB', hDue',
        fun hrec => TcpLayerTopRowsInvPlus.recordsInv_of_rows hrec h2_cnt' hrows_all⟩

/-- **Phase 2 `call_send`.** -/
theorem call_send {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (urgent : Bool) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.Send nm urgent, data, out) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (call_send_records now nm urgent data out hrel hreads hrows hnb hdue).toCallObl

/-- **`call_send`, carried** over `TcpTopInvPlus`. -/
theorem call_send_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (urgent : Bool) (data out : Slice U8)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h) :
    TcpLayerTopRowsInvPlus.CallOblPlus mem laws config key s l h now (.Send nm urgent, data, out) :=
  TcpLayerTopRowsInvPlus.callOblPlus_of_records H (fun _ reads rows notBefore due =>
    call_send_records now nm urgent data out H.toRel reads rows notBefore due)

#print axioms call_send_records
#print axioms call_send
#print axioms call_send_plus

end TcpLayerTopDataSend
