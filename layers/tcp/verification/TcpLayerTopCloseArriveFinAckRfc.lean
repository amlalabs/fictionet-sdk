import TcpLayerTopCloseArriveCommon
import TcpProtoSpec.SendStream
import TcpLayerTopDataRfcRx
import TcpLayerTopDataGeneralClassify
import TcpLayerTopCloseArriveAckSyncSpec
import TcpLayerTopCloseArriveTwRfc

/-! # Phase 3 (close): our FIN on a LAST-ACK row and the ACK that acknowledges it

RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE: "The only thing that can
arrive in this state is an acknowledgment of our FIN. If our FIN is now
acknowledged, delete the TCB, enter the CLOSED state, and return."

The Rust decides "our FIN is acknowledged" on the row (`after_ack`:
`Fin::Sent(at)` and SND.UNA past `at`); the RFC log decides it with
`ourFinAcked` (SND.UNA past the FIN's sequence number). This module links
the two.

* `una_snoc_process`: a `.process` arrival carrying <ACK> moves SND.UNA of
  the log to its ACK when the ACK is new and not past SND.NXT, and keeps
  the ISS and SND.NXT (RFC 9293 §3.10.7.4, fifth check).
* `fin_unacked_position`: on a CLOSING or LAST-ACK row whose FIN went
  out at `at'` (`lastAck_fin_position`: on a LAST-ACK row it did),
  SND.UNA is at or below it, and SND.MAX is right after it
  (`max = at' + 1`): the FIN is the last octet sent and is not yet
  acknowledged.
* `finAcked_snoc_ack`: on such a row, an in-range ACK (lifted to `ack`)
  leaves SND.UNA of the log at the row's new SND.UNA (`ack` when it is
  past SND.UNA), and our FIN is acknowledged in the log exactly when the
  Rust says so (`at' <` the new SND.UNA).
* `lastAck_log_after`, `lastAck_rfc_after`: the log facts of a LAST-ACK
  arrival that `lastAck_close_step` takes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinAckRfc

open TcpLayerArrive (ofNat32 le32_nat lt32_nat)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

/-- SND.UNA, the ISS and SND.NXT of the log after a `.process` arrival with
<ACK> (RFC 9293 §3.10.7.4, fifth check: "If SND.UNA < SEG.ACK =< SND.NXT,
then set SND.UNA <- SEG.ACK"). -/
theorem una_snoc_process (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true) :
    (sndState a (p ++ [.received x])).una =
      (if lt32 (sndState a p).una x.seg.header.ack && le32 x.seg.header.ack (sndState a p).nxt
       then x.seg.header.ack else (sndState a p).una) ∧
    (sndState a (p ++ [.received x])).iss = (sndState a p).iss ∧
    (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  have h : sndState a (p ++ [.received x]) = sndStep a (sndState a p) (p, .received x) := by
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [h]
  unfold sndStep
  simp only [hact, beq_self_eq_true, hack, hiss, Bool.and_self, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> trivial

/-- `UInt32` positions as `Nat` residues. -/
private theorem pos_toNat (s : UInt32) (k : Nat) :
    (s + UInt32.ofNat k).toNat = (s.toNat + k % 4294967296) % 4294967296 :=
  TcpProtoSpec.SendStream.toNat_pos s k

private theorem toNat_eq_of_eq {u v : UInt32} (h : u = v) : u.toNat = v.toNat := by rw [h]

private theorem fin_unacked_position_of_log {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (h4t : HasFourTuple c.state)
    (hofa : ourFinAcked inc.agreed inc.proto = false)
    (at' : U64) (hsent : c.send.fin = conn.Fin.Sent at')
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (hiss_le_una : c.send.iss.val ≤ c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hfin_wf : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0))
    (hmax_buf : c.send.max.val ≤ textStart c + c.send.buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) :
    c.send.una.val ≤ at'.val ∧ c.send.max.val = at'.val + 1 ∧
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := by
  have hof : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := (hm.fin_sent_iff h4t).1 at' hsent
  -- the log's send positions from its ISS
  have hev : ∀ pe ∈ withPrefix (proj (entries inc.log)), EventOk net (cfgOf secret) inc.agreed pe :=
    htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  rcases TcpProtoSpec.SendStream.seqState (fun _ _ => True) (entries inc.log) htr.1 hev
      (fun pe _ => by split <;> intros <;> trivial) with
    ⟨_, noSyn, _⟩ | ⟨s, U, hs, hI⟩
  · have noFin : ourFinSeq inc.proto = none := noSyn.fin
    rw [noFin] at hof
    cases hof
  have hiss_lt_max : c.send.iss.val < c.send.max.val := by
    by_contra hnot
    have heq : c.send.max.val = c.send.iss.val := by omega
    have noIss := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) inc.proto
      (hm.unsent_syn_no_syns h4t heq)
    change (sndState inc.agreed inc.proto).iss = some s at hs
    rw [noIss] at hs
    cases hs
  obtain ⟨hst_iss, hst_una, hst_nxt, hst_syn, -⟩ := hm.snd_sync h4t hiss_lt_max
  have hs_eq : s = UInt32.ofNat c.send.iss.val := by
    have h0 : (sndState inc.agreed inc.proto).iss = some s := hs
    rw [h0] at hst_iss; exact Option.some.inj hst_iss
  set N := sentNew inc.agreed (entries inc.log) with hN
  have hfin_pos : UInt32.ofNat at'.val = s + UInt32.ofNat (1 + N) := hI.fin _ hof
  have hnxt_pos : (sndState inc.agreed inc.proto).nxt = s + UInt32.ofNat (1 + N + 1) := by
    have h0 := hI.nxt
    have h1 : (ourFinSeq (proj (entries inc.log))).isSome.toNat = 1 := by
      show (ourFinSeq inc.proto).isSome.toNat = 1
      rw [hof]; rfl
    rw [h1] at h0; exact h0
  have huna_pos : (sndState inc.agreed inc.proto).una = s + UInt32.ofNat U := hI.una
  have huLe : U ≤ 1 + N + 1 := by
    have h0 := hI.uLe
    have h1 : (ourFinSeq (proj (entries inc.log))).isSome.toNat = 1 := by
      show (ourFinSeq inc.proto).isSome.toNat = 1
      rw [hof]; rfl
    rw [h1] at h0; exact h0
  have hspan : 1 + N ≤ U + 2 ^ 30 + 2 ^ 16 := hI.span
  -- the same positions as residues
  have hsT : s.toNat = c.send.iss.val % 4294967296 := by rw [hs_eq, ofNat32]
  have eA : at'.val % 4294967296 = (c.send.iss.val % 4294967296 + (1 + N) % 4294967296) % 4294967296 := by
    have h0 := toNat_eq_of_eq hfin_pos
    rw [ofNat32, pos_toNat, hsT] at h0; exact h0
  have eM : c.send.max.val % 4294967296 =
      (c.send.iss.val % 4294967296 + (1 + N + 1) % 4294967296) % 4294967296 := by
    have h0 := toNat_eq_of_eq (hst_nxt.symm.trans hnxt_pos)
    rw [ofNat32, pos_toNat, hsT] at h0; exact h0
  have eU : c.send.una.val % 4294967296 =
      (c.send.iss.val % 4294967296 + U % 4294967296) % 4294967296 := by
    have h0 := toNat_eq_of_eq (hst_una.symm.trans huna_pos)
    rw [ofNat32, pos_toNat, hsT] at h0; exact h0
  -- our FIN is not acknowledged in the log
  have hnot : ¬ (0 < (c.send.una.val % 4294967296 + 4294967296 - at'.val % 4294967296) % 4294967296 ∧
      (c.send.una.val % 4294967296 + 4294967296 - at'.val % 4294967296) % 4294967296 < 2147483648) := by
    intro hlt
    have h0 : ourFinAcked inc.agreed inc.proto = true := by
      unfold ourFinAcked
      rw [hof, hst_una]
      simp only [lt32_nat, ofNat32, decide_eq_true_eq]
      exact hlt
    rw [h0] at hofa; cases hofa
  -- what the row writes: the text so far and our FIN
  have hwr := hm.written_eq h4t
  have hwr_le : written (entries inc.log) ≤ N :=
    TcpLayerTopCloseArriveCommon.written_le_sentNew_of_endpoint htr hof
  rw [hwr] at hwr_le
  have htext_le_max : textStart c ≤ c.send.max.val := by
    unfold textStart
    omega
  rw [Nat.max_eq_left htext_le_max] at hwr_le
  rw [hsent] at hmax_buf
  obtain ⟨hfw1, hfw2⟩ := hfin_wf at' hsent
  by_cases hle : c.send.una.val ≤ at'.val
  · have hA := hfw1 hle
    simp only [hle, ↓reduceIte] at hmax_buf
    refine ⟨hle, ?_, hof⟩
    omega
  · exfalso
    have hlen := hfw2 (by omega)
    simp only [hle, ↓reduceIte] at hmax_buf
    have hmax_start : c.send.max.val = textStart c := by omega
    by_cases unaAtIss : c.send.una.val = c.send.iss.val
    · have unacked : (sndState inc.agreed inc.proto).synAcked = false := by
        rw [hst_syn, unaAtIss]
        simp
      have noAdvance : U = 0 := hI.uZero unacked
      unfold textStart at hmax_start
      omega
    · unfold textStart at hmax_start
      omega

/-- **Our FIN, sent and not yet acknowledged, on a CLOSING or LAST-ACK row**
(RFC 9293 §3.10.7.4): SND.UNA is at or below it, and SND.MAX is right after
it (the FIN is the last octet sent). -/
theorem fin_unacked_position {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck)
    (at' : U64) (hsent : c.send.fin = conn.Fin.Sent at')
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (hiss_le_una : c.send.iss.val ≤ c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hfin_wf : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0))
    (hmax_buf : c.send.max.val ≤ textStart c + c.send.buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) :
    c.send.una.val ≤ at'.val ∧ c.send.max.val = at'.val + 1 ∧
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := by
  have h4t : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hofa : ourFinAcked inc.agreed inc.proto = false := by
    have hss := (hm.state_sync h4t).2.2.2
    rcases hst with h | h <;> rw [h] at hss <;> exact hss
  exact fin_unacked_position_of_log hm h4t hofa at' hsent htr hiss_le_una huna_le_max hfin_wf hmax_buf

/-- **Our FIN on a LAST-ACK row** (RFC 9293 §3.10.7.4): it went out at `at'`,
SND.UNA is at or below it, and SND.MAX is right after it. -/
theorem lastAck_fin_position {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .LastAck)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (hiss_le_una : c.send.iss.val ≤ c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hfin_wf : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0))
    (hmax_buf : c.send.max.val ≤ textStart c + c.send.buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) :
    ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ c.send.una.val ≤ at'.val ∧
      c.send.max.val = at'.val + 1 ∧ ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := by
  have h4t : HasFourTuple c.state := by rw [hst]; trivial
  have hla : lastAck inc.agreed inc.proto = true := by
    have h0 := (hm.state_sync h4t).2.2.1
    rw [hst] at h0; exact h0
  have hfs_some : (ourFinSeq inc.proto).isSome = true := by
    unfold lastAck at hla
    simp only [Bool.and_eq_true] at hla
    exact hla.1.2
  obtain ⟨at', hsent⟩ : ∃ at' : U64, c.send.fin = conn.Fin.Sent at' := by
    have hne := hm.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inl hst))))
    cases hf : c.send.fin with
    | None => exact absurd hf hne
    | Queued =>
      have h0 := (hm.fin_sent_iff h4t).2 (Or.inr hf)
      rw [h0] at hfs_some; cases hfs_some
    | Sent at' => exact ⟨at', rfl⟩
  exact ⟨at', hsent, fin_unacked_position hm (Or.inr hst) at' hsent htr hiss_le_una huna_le_max
    hfin_wf hmax_buf⟩

/-- **The ACK that may acknowledge our FIN** (RFC 9293 §3.10.7.4): an in-range ACK,
lifted by the Rust to `ack`, leaves SND.UNA of the log at the row's new
SND.UNA (`ack` when it is past SND.UNA), and our FIN is acknowledged in the
log exactly when the Rust says so. -/
theorem finAcked_snoc_ack (a : Agreed) (p : List Event) (x : Rx)
    (una max mw w ack at' : Nat)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true)
    (hst_una : (sndState a p).una = UInt32.ofNat una)
    (hst_nxt : (sndState a p).nxt = UInt32.ofNat max)
    (hof : ourFinSeq p = some (UInt32.ofNat at'))
    (hx_ack : x.seg.header.ack = UInt32.ofNat w) (hw : w < 4294967296)
    (hU : 4294967296 ≤ una)
    (hlift : ack = TcpLayerAcceptable.lifted una w)
    (hin : una - mw ≤ ack ∧ ack ≤ max) (hmw : mw ≤ 1073725440)
    (huna_le : una ≤ at') (hmax : max = at' + 1) (hflight : max - una ≤ 1073741826) :
    (sndState a (p ++ [.received x])).una = UInt32.ofNat (if una < ack then ack else una) ∧
    ourFinSeq (p ++ [.received x]) = some (UInt32.ofNat at') ∧
    ourFinAcked a (p ++ [.received x]) = decide (at' < (if una < ack then ack else una)) := by
  have hackw : ack % 4294967296 = w := by
    rw [hlift]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  obtain ⟨hu, -, -⟩ := una_snoc_process a p x hact hack hiss
  rw [hx_ack, hst_una, hst_nxt] at hu
  have hof' : ourFinSeq (p ++ [.received x]) = some (UInt32.ofNat at') := by
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]; exact hof
  have hfa : ∀ v : Nat, una ≤ v → v ≤ max →
      (sndState a (p ++ [.received x])).una = UInt32.ofNat v →
      ourFinAcked a (p ++ [.received x]) = decide (at' < v) := by
    intro v hv1 hv2 hv
    unfold ourFinAcked
    rw [hof', hv]
    simp only [lt32_nat, ofNat32, decide_eq_decide]
    constructor
    · intro h; omega
    · intro h; omega
  by_cases hlt : una < ack
  · have hadv : (lt32 (UInt32.ofNat una) (UInt32.ofNat w) &&
        le32 (UInt32.ofNat w) (UInt32.ofNat max)) = true := by
      simp only [lt32_nat, le32_nat, ofNat32, Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hwa : UInt32.ofNat w = UInt32.ofNat ack := by
      apply UInt32.toNat_inj.mp
      simp only [ofNat32]
      omega
    rw [hadv] at hu
    simp only [↓reduceIte] at hu
    have hu' : (sndState a (p ++ [.received x])).una = UInt32.ofNat ack := hu.trans hwa
    simp only [hlt, ↓reduceIte]
    exact ⟨hu', hof', hfa ack (by omega) hin.2 hu'⟩
  · have hadv : (lt32 (UInt32.ofNat una) (UInt32.ofNat w) &&
        le32 (UInt32.ofNat w) (UInt32.ofNat max)) = false := by
      simp only [lt32_nat, ofNat32, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      omega
    rw [hadv] at hu
    simp only [Bool.false_eq_true, ↓reduceIte] at hu
    simp only [hlt, ↓reduceIte]
    exact ⟨hu, hof', hfa una (le_refl _) (by omega) hu⟩


/-- Once a log has acknowledged the local FIN, it has acknowledged everything
sent. Both positions are exactly one past that FIN. -/
theorem snd_una_eq_nxt_of_fin_acked {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (acked : ourFinAcked a (proj tr) = true) :
    (sndState a (proj tr)).iss.isSome = true ∧
      (sndState a (proj tr)).una = (sndState a (proj tr)).nxt := by
  obtain ⟨position, fin⟩ : ∃ position, ourFinSeq (proj tr) = some position := by
    cases h : ourFinSeq (proj tr) with
    | none => unfold ourFinAcked at acked; rw [h] at acked; cases acked
    | some position => exact ⟨position, rfl⟩
  have events : ∀ pe ∈ withPrefix (proj tr), EventOk net (cfgOf secret) a pe :=
    trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  rcases TcpProtoSpec.SendStream.seqState (fun _ _ => True) tr trace.1 events
      (fun pe _ => by split <;> intros <;> trivial) with
    ⟨_, noSyn, _⟩ | ⟨iss, una, present, stream⟩
  · rw [noSyn.fin] at fin
    cases fin
  have before := stream.fin _ fin
  have acknowledged : lt32 (iss + UInt32.ofNat (1 + sentNew a tr))
      (iss + UInt32.ofNat una) = true := by
    unfold ourFinAcked at acked
    rw [fin, before, stream.una] at acked
    exact acked
  have beyond : 1 + sentNew a tr < una := by
    by_contra within
    have le : una ≤ 1 + sentNew a tr := by omega
    have span := stream.span
    rw [TcpProtoSpec.SendStream.lt32_pos_rev iss le (by omega)] at acknowledged
    cases acknowledged
  have maximum := stream.uLe
  rw [fin] at maximum
  change una ≤ 1 + sentNew a tr + 1 at maximum
  have exactNext : una = 1 + sentNew a tr + 1 := by omega
  have sent := stream.nxt
  rw [fin] at sent
  change (sndState a (proj tr)).nxt = iss + UInt32.ofNat (1 + sentNew a tr + 1) at sent
  exact ⟨by rw [present]; rfl, by rw [stream.una, sent, exactNext]⟩

/-- A later synchronized arrival cannot unacknowledge a FIN already covered
by the matched row's log. -/
theorem our_fin_stays_acked_on_arrival {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {reopened : Bool} {x : Rx}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (acked : ourFinAcked a (proj tr) = true) (noSyn : x.seg.header.flags.syn = false) :
    ∃ position, ourFinSeq (proj tr) = some position ∧
      ourFinAcked a (proj tr ++ [.received x]) = true := by
  obtain ⟨iss, noFlight⟩ := snd_una_eq_nxt_of_fin_acked trace acked
  have kept := TcpLayerTopCloseArriveTwRfc.sndState_snoc_tw (x := x) iss noFlight
    (Or.inl (by simp [Segment.isInitialSyn, noSyn]))
  cases sent : ourFinSeq (proj tr) with
  | none => unfold ourFinAcked at acked; rw [sent] at acked; cases acked
  | some position =>
    refine ⟨position, rfl, ?_⟩
    unfold ourFinAcked
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, kept.2.1]
    exact acked

/-- The actual successful FIN-WAIT-1 ACK only moves to FIN-WAIT-2 when
it crosses the sent FIN. The FIN marker, clock, and receiver are preserved. -/
theorem finWait1_native_go {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c after : conn.Conn B E} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (state : c.state = .FinWait1)
    (native : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after)) :
    ∃ ack, seq.lift_seq c.send.una seg.ack = ok ack ∧
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val) ∧
      after.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      after.recv = c.recv ∧ after.now = c.now ∧ after.send.fin = c.send.fin ∧
      after.state = (if (match c.send.fin with
        | .Sent at' => decide (at'.val < after.send.una.val)
        | _ => false) then .FinWait2 else .FinWait1) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, step, result, ran, lifted, outside, inside, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      (iR := iR) (iM := iM) (eR := eR) (eM := eM) lwB lwE c seg sack sackLen
      env.state env.cold env.send_buf env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [native] at ran
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ran)
  subst step result
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨_, _, _, _, _, _, _, _, _, _, una, _, _, _, recv, clock, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, afterAck⟩ := inside inRange
  let acked : Bool := match c.send.fin with
    | .Sent at' => decide (at'.val < after.send.una.val)
    | _ => false
  have decision : (match c.send.fin with
      | .Sent at' => decide (at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val))
      | _ => false) = acked := by
    dsimp only [acked]
    rw [una]
    cases c.send.fin with
    | None | Queued => rfl
    | Sent at' =>
      by_cases advance : c.send.una.val < ack.val <;> simp only [advance, ↓reduceIte]
  refine ⟨ack, lifted, inRange, una, recv, clock, ?_⟩
  change after.send.fin = c.send.fin ∧ after.state = (if acked then .FinWait2 else .FinWait1)
  cases verdict : acked with
  | false =>
    obtain ⟨_, sameState, _, _, _, fin, _⟩ := afterAck.1 (decision.trans verdict)
    exact ⟨fin, by simpa only [verdict, Bool.false_eq_true, ↓reduceIte] using sameState.trans state⟩
  | true =>
    obtain ⟨_, wait2, _, _, _, _, fin, _⟩ := (afterAck.2 (decision.trans verdict)).1 state
    exact ⟨fin, by simpa only [verdict, ↓reduceIte] using wait2⟩

/-- Link the actual accepted ACK to the post-arrival FIN decision on a
FIN-WAIT-1 row. Both unchanged and advancing SND.UNA use the same lifted
ACK readback. A queued but unsent FIN cannot be acknowledged. -/
theorem finWait1_fin_acked_of_go {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (state : c.state = .FinWait1)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (native : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (action : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wireAck : x.seg.header.ack = UInt32.ofNat seg.ack.val)
    (finWf : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0))
    (maxBuf : c.send.max.val ≤ textStart c + c.send.buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) :
    ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      (match c.send.fin with | .Sent at' => decide (at'.val < after.send.una.val) | _ => false) := by
  have tuple : HasFourTuple c.state := by rw [state]; trivial
  have before : ourFinAcked inc.agreed inc.proto = false := by
    have synced := (hm.state_sync tuple).2.2.2
    rw [state] at synced
    exact synced
  have noFin (unsent : c.send.fin = .None ∨ c.send.fin = .Queued) :
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    apply TcpLayerTopCloseArriveRfc.ourFinAcked_false_of_ourFinSeq_none
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]
    exact (hm.fin_sent_iff tuple).2 unsent
  cases fin : c.send.fin with
  | None => exact noFin (Or.inl fin)
  | Queued => exact noFin (Or.inr fin)
  | Sent at' =>
    obtain ⟨untilFin, maxAtFin, logFin⟩ := fin_unacked_position_of_log
      hm tuple before at' fin trace env.iss_le_una env.una_le_max finWf maxBuf
    have sent : c.send.iss.val < c.send.max.val := by
      have := env.iss_le_una
      omega
    have snd := hm.snd_sync tuple sent
    have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [snd.1]; rfl
    obtain ⟨ack, lifted, inRange, una, _, _, _, _⟩ := finWait1_native_go env state native
    have unaLo : 4294967296 ≤ c.send.una.val := by
      have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
      exact (cycle ▸ env.iss_lo).trans env.iss_le_una
    have unaBound : c.send.una.val < 2 ^ 62 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
      rw [← limit]
      exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨liftedAck, liftRead, liftValue⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una seg.ack unaBound)
    have same := TcpLayerArrive.ok_inj (liftRead.symm.trans lifted)
    subst liftedAck
    have wireBound : seg.ack.val < 4294967296 := by have bound := seg.ack.hBounds; simpa using bound
    have log := (finAcked_snoc_ack inc.agreed inc.proto x c.send.una.val c.send.max.val
      c.send.max_window.val seg.ack.val ack.val at'.val action ackFlag iss env.snd_una env.snd_nxt
      logFin wireAck wireBound unaLo liftValue inRange env.max_window_le untilFin maxAtFin
      env.flight_le).2.2
    rw [una, log]
    split <;> rfl

#print axioms snd_una_eq_nxt_of_fin_acked
#print axioms our_fin_stays_acked_on_arrival
#print axioms finWait1_native_go
#print axioms finWait1_fin_acked_of_go

/-- **The log of a LAST-ACK row after the arrival** (RFC 9293 §3.10.7.4): a
`.process` arrival keeps the log in LAST-ACK (the peer's FIN taken, ours
sent, not closed first), not in TIME-WAIT, not ended, with no RST close
awaited and no abort pending. -/
theorem lastAck_log_after (a : Agreed) (p : List Event) (x : Rx)
    (hla : lastAck a p = true) (hend : ended p = false)
    (hact : x.d.action = .process) :
    lastAck a (p ++ [.received x]) = true ∧
    timeWait a (p ++ [.received x]) = false ∧
    ended (p ++ [.received x]) = false ∧
    awaitingRstClose (p ++ [.received x]) = false ∧
    pendingAbort a (p ++ [.received x]) = false := by
  have hla' := hla
  unfold lastAck at hla'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hla'
  obtain ⟨⟨hac, hof⟩, hpf⟩ := hla'
  obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.mp hpf
  have hac' := TcpLayerTopCloseArriveRfc.activeClose_snoc_received a p x
  have hof' := TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received p x
  have hpf' := TcpLayerTopCloseArriveRfc.peerFinSeq_snoc_received_of_some a p x hfs
  refine ⟨?_, ?_, ?_, ?_, by unfold pendingAbort; simp⟩
  · unfold lastAck
    rw [hac', hof', hpf', hac]
    simpa using hof
  · unfold timeWait
    rw [hac', hac]
    rfl
  · unfold ended at hend ⊢
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hend, hact]
  · unfold awaitingRstClose lastRxTx
    rw [List.filter_append]
    simp [hact]

/-- **The RFC facts of a LAST-ACK arrival whose ACK acknowledges our FIN**
(RFC 9293 §3.10.7.4): on a LAST-ACK row whose log is `inc`, a `.process`
arrival with an in-range ACK (lifted by the Rust to `ack`) that takes
SND.UNA past our FIN (`Fin.Sent at'`, `at' <` the new SND.UNA) leaves the
log in LAST-ACK with our FIN acknowledged, not in TIME-WAIT, not ended,
with no RST close awaited and no abort pending, and the ISS unchanged. -/
theorem lastAck_rfc_after {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .LastAck)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (hiss_le_una : c.send.iss.val ≤ c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hfin_wf : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0))
    (hmax_buf : c.send.max.val ≤ textStart c + c.send.buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (huna_iss : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (x : Rx) (w ack mw : Nat)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hx_ack : x.seg.header.ack = UInt32.ofNat w) (hw : w < 4294967296)
    (hU : 4294967296 ≤ c.send.una.val)
    (hlift : ack = TcpLayerAcceptable.lifted c.send.una.val w)
    (hin : c.send.una.val - mw ≤ ack ∧ ack ≤ c.send.max.val) (hmw : mw ≤ 1073725440)
    (hacked : ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if c.send.una.val < ack then ack else c.send.una.val)) :
    (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss ∧
    ended (inc.proto ++ [.received x]) = false ∧
    awaitingRstClose (inc.proto ++ [.received x]) = false ∧
    pendingAbort inc.agreed (inc.proto ++ [.received x]) = false ∧
    lastAck inc.agreed (inc.proto ++ [.received x]) = true ∧
    ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true ∧
    timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
  obtain ⟨at', hsent, hle, hmax, hof⟩ := lastAck_fin_position hm hst htr hiss_le_una huna_le_max
    hfin_wf hmax_buf
  obtain ⟨at2, hsent2, hlt⟩ := hacked
  rw [hsent] at hsent2
  obtain rfl : at' = at2 := by cases hsent2; rfl
  have h4t : HasFourTuple c.state := by rw [hst]; trivial
  have hiss_lt_max : c.send.iss.val < c.send.max.val := by
    rcases Nat.lt_or_eq_of_le hiss_le_una with h | h
    · omega
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq h.symm) with h1 | h1 | h1 | h1 <;> rw [hst] at h1 <;> cases h1
  obtain ⟨hst_iss, hst_una, hst_nxt, -⟩ := hm.snd_sync h4t hiss_lt_max
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hst_iss]; rfl
  have hss := hm.state_sync h4t
  rw [hst] at hss
  obtain ⟨-, -, hla, -⟩ := hss
  obtain ⟨-, -, hfa⟩ := finAcked_snoc_ack inc.agreed inc.proto x c.send.una.val c.send.max.val
    mw w ack at'.val hact hack hiss hst_una hst_nxt hof hx_ack hw hU hlift hin hmw hle hmax hflight
  obtain ⟨-, hiss1, -⟩ := una_snoc_process inc.agreed inc.proto x hact hack hiss
  obtain ⟨hla1, htw1, hend1, hnrst1, hpab1⟩ := lastAck_log_after inc.agreed inc.proto x hla
    hm.not_ended hact
  refine ⟨hiss1, hend1, hnrst1, hpab1, hla1, ?_, htw1⟩
  rw [hfa]
  exact decide_eq_true hlt

#print axioms TcpLayerTopCloseArriveFinAckRfc.una_snoc_process
#print axioms TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position
#print axioms TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position
#print axioms TcpLayerTopCloseArriveFinAckRfc.finAcked_snoc_ack
#print axioms TcpLayerTopCloseArriveFinAckRfc.lastAck_log_after
#print axioms TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after

end TcpLayerTopCloseArriveFinAckRfc
