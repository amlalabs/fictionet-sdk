import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc receiveState_none_of_noProc)
open TcpLayerArrive (ofNat32 le32_nat)
open TcpLayerTopDataProcPos (ofNat32_add_eq ofNat32_sub_toNat le32_ofNat_true le32_ofNat_false
  inRange32_iff_nat consumePositions_eq_of_prefix)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRecv

/-- Each of those octets is an accepted octet at its stream offset. -/
theorem acceptedBytes_synText {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (j, x.seg.data.getD j 0) ∈ acceptedBytes a' (p ++ [.received x]) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText hnp htaken hfin hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  intro j hj
  have hfd : x.seg.firstDataSeq = x.seg.header.seq + 1 := by
    unfold Segment.firstDataSeq; rw [hsyn]; rfl
  have hy : x.seg.header.seq + 1 + UInt32.ofNat j = UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) :=
    (ofNat_toNat_succ_add _ _).symm
  have hmem : (synTextPositions x.seg.header.seq k).contains
      (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hle' : le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, ← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
  have hsub : (x.seg.header.seq + 1 + UInt32.ofNat j - (x.seg.header.seq + 1)).toNat = j := by
    rw [hy, ← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
    omega
  unfold acceptedBytes
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [h0, hrs, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      Option.bind_none, List.nil_append, hpos]
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [hfd, hmem, hle', Bool.and_true, Bool.true_and, eq_self_iff_true, ↓reduceIte,
      hsub, Nat.zero_add]
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hr : r.taken = false := TcpLayerTopHandshakeSynSentAgreedBase.taken_false_of_ne
        (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      have hq0 : receiveState a' q = none :=
        receiveState_none_of_noProc a' q
          (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hq)
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq, hq0, hr]
      simp
    | _ => rfl

/-- The stream the receiver holds after such a `<SYN,ACK>`: the first `k`
octets of its text, in order. -/
theorem peerOctets_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length) (hd : x.seg.data.length < 4294967296)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (peerOctets a' (p ++ [.received x]))[j]? = some (some (x.seg.data.getD j 0)) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText' hnp htaken hoff hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  have hfresh : (receivePositions a' p x).filterMap (fun y =>
      if le32 (x.seg.header.seq + 1) y && !([] : List UInt32).contains y then
        (octetAt x.seg y).map (y, ·) else none) =
      (List.range k).map (fun i =>
        (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), x.seg.data.getD i 0)) := by
    rw [hpos]
    unfold synTextPositions
    rw [List.filterMap_map]
    apply filterMap_eq_map_of
    intro i hi
    have hi' := List.mem_range.mp hi
    have hle : le32 (x.seg.header.seq + 1) (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i)) = true := by
      rw [← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
    simp only [Function.comp_apply, hle, List.contains_nil, Bool.not_false, Bool.and_self,
      ↓reduceIte, octetAt_synText hsyn i (by omega) hd, Option.map_some]
  intro j hj
  unfold peerOctets recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have hpre : (withPrefix p).foldl (recvOctetStep a') ⟨[], []⟩ = ⟨[], []⟩ := recvOctets_noProc a' hnp
  rw [hpre]
  simp only [recvOctetStep, hrs, h0, Option.getD_none, htaken, Bool.not_false, Bool.and_self,
    ↓reduceIte, List.nil_append, hfresh]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show x.seg.header.seq.toNat + 1 + k - (x.seg.header.seq.toNat + 1) = k by omega]
  rw [filterMap_eq_map_of _ (fun i => List.lookup
      (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)
      (List.map (fun i => (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), List.getD x.seg.data i 0))
        (List.range k))) _ (fun i _ => by simp)]
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, ofNat32_add_eq,
    lookup_synText _ _ k hk j hj]
/-- Each of those octets is an accepted octet at its stream offset. -/
theorem acceptedBytes_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (j, x.seg.data.getD j 0) ∈ acceptedBytes a' (p ++ [.received x]) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText' hnp htaken hoff hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  intro j hj
  have hfd : x.seg.firstDataSeq = x.seg.header.seq + 1 := by
    unfold Segment.firstDataSeq; rw [hsyn]; rfl
  have hy : x.seg.header.seq + 1 + UInt32.ofNat j = UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) :=
    (ofNat_toNat_succ_add _ _).symm
  have hmem : (synTextPositions x.seg.header.seq k).contains
      (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hle' : le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, ← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
  have hsub : (x.seg.header.seq + 1 + UInt32.ofNat j - (x.seg.header.seq + 1)).toNat = j := by
    rw [hy, ← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
    omega
  unfold acceptedBytes
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [h0, hrs, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      Option.bind_none, List.nil_append, hpos]
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [hfd, hmem, hle', Bool.and_true, Bool.true_and, eq_self_iff_true, ↓reduceIte,
      hsub, Nat.zero_add]
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hr : r.taken = false := TcpLayerTopHandshakeSynSentAgreedBase.taken_false_of_ne
        (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      have hq0 : receiveState a' q = none :=
        receiveState_none_of_noProc a' q
          (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hq)
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq, hq0, hr]
      simp
    | _ => rfl

/-- `d` data octets received: RCV.NXT passed the text and the FIN. -/
theorem rcvdData_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    rcvdData a' (p ++ [.received x]) = d := by
  have hs := x.seg.header.seq.toNat_lt
  unfold rcvdData
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append,
    List.sum_eq_zero (l := List.map _ (withPrefix p)), Nat.zero_add]
  rotate_left
  · intro n hn
    obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq]
      cases receiveState a' q <;> rfl
    | _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [receiveState_synTextFin hnp htaken hfin hlen hpos hd hest,
    receiveState_none_of_noProc a' p hnp]
  simp only [↓reduceIte]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
  omega

/-- The stream after a `<SYN,ACK>` whose text and FIN were taken: its `d`
octets of text, in order (the FIN's position carries none). -/
theorem peerOctets_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hdd : x.seg.data.length = d) (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < d, (peerOctets a' (p ++ [.received x]))[j]? = some (some (x.seg.data.getD j 0)) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synTextFin hnp htaken hfin hlen hpos hd hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  have hend : octetAt x.seg (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) = none := by
    rw [← hdd]; exact octetAt_synText_end hsyn (by omega)
  have hfresh : (receivePositions a' p x).filterMap (fun y =>
      if le32 (x.seg.header.seq + 1) y && !([] : List UInt32).contains y then
        (octetAt x.seg y).map (y, ·) else none) =
      (List.range d).map (fun i =>
        (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), x.seg.data.getD i 0)) := by
    rw [hpos]
    unfold synTextPositions
    rw [List.range_succ, List.map_append, List.filterMap_append]
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil, hend,
      Option.map_none, ite_self, List.append_nil]
    rw [List.filterMap_map]
    apply filterMap_eq_map_of
    intro i hi
    have hi' := List.mem_range.mp hi
    have hle : le32 (x.seg.header.seq + 1) (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i)) = true := by
      rw [← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
    simp only [Function.comp_apply, hle, List.contains_nil, Bool.not_false, Bool.and_self,
      ↓reduceIte, octetAt_synText hsyn i (by omega) (by omega), Option.map_some]
  intro j hj
  unfold peerOctets recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have hpre : (withPrefix p).foldl (recvOctetStep a') ⟨[], []⟩ = ⟨[], []⟩ := recvOctets_noProc a' hnp
  rw [hpre]
  simp only [recvOctetStep, hrs, h0, Option.getD_none, htaken, Bool.not_false, Bool.and_self,
    ↓reduceIte, List.nil_append, hfresh]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show x.seg.header.seq.toNat + 1 + (d + 1) - (x.seg.header.seq.toNat + 1) = d + 1 by omega,
    List.range_succ, List.filterMap_append]
  have heqd : (some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) ==
      some (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat d)) = true := by
    rw [ofNat32_add_eq]; simp
  simp only [List.filterMap_cons, List.filterMap_nil, heqd, ↓reduceIte, List.append_nil]
  rw [filterMap_eq_map_of _ (fun i => List.lookup
      (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)
      (List.map (fun i => (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), List.getD x.seg.data i 0))
        (List.range d))) _ (fun i hi => by
          have hi' := List.mem_range.mp hi
          have hne : (some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) ==
              some (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)) = false := by
            rw [ofNat32_add_eq]
            simp only [beq_iff_eq, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
            intro heq
            have := congrArg UInt32.toNat heq
            rw [ofNat32, ofNat32] at this
            omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte])]
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, ofNat32_add_eq,
    lookup_synText _ _ d (by omega) j hj]

/-- Each of those octets is an accepted octet at its offset (the FIN bounds
them). -/
theorem acceptedBytes_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hdd : x.seg.data.length = d) (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < d, (j, x.seg.data.getD j 0) ∈ acceptedBytes a' (p ++ [.received x]) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synTextFin hnp htaken hfin hlen hpos hd hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  intro j hj
  have hfd : x.seg.firstDataSeq = x.seg.header.seq + 1 := by
    unfold Segment.firstDataSeq; rw [hsyn]; rfl
  have hy : x.seg.header.seq + 1 + UInt32.ofNat j = UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) :=
    (ofNat_toNat_succ_add _ _).symm
  have hmem : (synTextPositions x.seg.header.seq (d + 1)).contains
      (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  have hle' : le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, ← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
  have hlt' : lt32 (x.seg.header.seq + 1 + UInt32.ofNat j)
      (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) = true := by
    rw [hy, TcpLayerArrive.lt32_nat, decide_eq_true_eq, ofNat32, ofNat32]
    omega
  have hsub : (x.seg.header.seq + 1 + UInt32.ofNat j - (x.seg.header.seq + 1)).toNat = j := by
    rw [hy, ← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
    omega
  unfold acceptedBytes
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [h0, hrs, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      Option.bind_none, List.nil_append, hpos]
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [hfd, hmem, hle', hlt', Bool.and_true, Bool.true_and, eq_self_iff_true, ↓reduceIte,
      hsub, Nat.zero_add]
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hr : r.taken = false := TcpLayerTopHandshakeSynSentAgreedBase.taken_false_of_ne
        (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      have hq0 : receiveState a' q = none :=
        receiveState_none_of_noProc a' q
          (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hq)
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq, hq0, hr]
      simp
    | _ => rfl

end TcpLayerTopHandshakeSynSentEstTextRecv

#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.acceptedBytes_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.rcvdData_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerOctets_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.acceptedBytes_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerOctets_synText'
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.acceptedBytes_synText'
