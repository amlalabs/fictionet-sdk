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
import TcpLayer.Inv.TopInv.RowDefs.EndsAndIss
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveUntaken

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCommon

theorem withPrefix_snoc_local (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons u v ihv =>
      simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
        List.singleton_append, List.nil_append]
  simpa [withPrefix] using haux [] p

private theorem timesOk_snoc_inv (pre : List Event) (e : Event)
    (hT : TimesOk (pre ++ [e])) :
    TimesOk pre ∧ ∀ ev ∈ pre, ev.time ≤ e.time := by
  induction pre with
  | nil => exact ⟨trivial, fun _ h => by cases h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, TimesOk] at hT
      exact ⟨trivial, fun ev hev => by simp at hev; subst hev; exact hT.1⟩
    | cons b tl =>
      simp only [List.cons_append, TimesOk] at hT
      obtain ⟨hTr, hle⟩ := ih hT.2
      refine ⟨⟨hT.1, hTr⟩, fun ev hev => ?_⟩
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hr
      · exact Nat.le_trans hT.1 (hle b (List.mem_cons_self ..))
      · exact hle ev (List.mem_cons.mpr hr)

theorem tsState_lastRecord_le_lastSegment (a : Agreed) (p : List Event)
    (hT : TimesOk p) :
    ∀ tc, tsState a p = some tc →
      tc.lastRecordMs ≤ tc.lastSegmentMs ∧ ∃ ev ∈ p, ev.time = tc.lastSegmentMs := by
  induction p using List.reverseRecOn with
  | nil => intro tc h; cases h
  | append_singleton pre e ih =>
    obtain ⟨hTpre, hle⟩ := timesOk_snoc_inv pre e hT
    intro tc htc
    unfold tsState at htc
    rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil] at htc
    change tsStep a (tsState a pre) (pre, e) = some tc at htc
    cases e with
    | sent s =>
      dsimp only [tsStep] at htc
      cases hpre : tsState a pre with
      | none => rw [hpre] at htc; cases htc
      | some c0 =>
        rw [hpre] at htc; obtain rfl := Option.some.inj htc
        obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre c0 hpre
        have hle0 : c0.lastSegmentMs ≤ s.t := by rw [← hte0]; exact hle ev0 hev0
        exact ⟨by dsimp only [tsAfterSend]; omega,
          .sent s, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    | received r =>
      dsimp only [tsStep, rxEffect] at htc
      split at htc
      · split at htc
        · unfold tsInitFrom at htc
          cases hv : r.d.tsVal with
          | none => rw [hv] at htc; cases htc
          | some v =>
            rw [hv] at htc; obtain rfl := Option.some.inj htc
            exact ⟨le_refl _, .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · cases hpre : tsState a pre with
          | none => rw [hpre] at htc; cases htc
          | some c0 =>
            rw [hpre] at htc; obtain rfl := Option.some.inj htc
            obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre c0 hpre
            have hle0 : c0.lastSegmentMs ≤ r.t := by rw [← hte0]; exact hle ev0 hev0
            exact ⟨by dsimp only; omega,
              .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · cases hpre : tsState a pre with
        | none =>
          rw [hpre] at htc
          dsimp only at htc
          split at htc
          · unfold tsInitFrom at htc
            cases hv : r.d.tsVal with
            | none => rw [hv] at htc; cases htc
            | some v =>
              rw [hv] at htc; obtain rfl := Option.some.inj htc
              exact ⟨le_refl _, .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
          · cases htc
        | some c0 =>
          rw [hpre] at htc
          obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre c0 hpre
          have hle0 : c0.lastSegmentMs ≤ r.t := by rw [← hte0]; exact hle ev0 hev0
          dsimp only at htc
          split at htc
          · obtain rfl := Option.some.inj htc
            refine ⟨?_, .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
            dsimp only; split_ifs <;> omega
          · obtain rfl := Option.some.inj htc
            exact ⟨by dsimp only; omega,
              .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    | closed _ _ | closeRequested _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ =>
      dsimp only [tsStep] at htc
      obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre tc htc
      exact ⟨hrec, ev0, List.mem_append_left _ hev0, hte0⟩

/-! ## `checksumOk` and `Received` symmetry under `netSwap` -/

theorem onesAdd_lt (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    onesAdd a b < 65536 := by
  unfold onesAdd; dsimp only; split <;> omega

private theorem onesAdd_right_comm (x a b : Nat) (hx : x < 65536) (ha : a < 65536) (hb : b < 65536) :
    onesAdd (onesAdd x a) b = onesAdd (onesAdd x b) a := by
  unfold onesAdd; dsimp only; split <;> split <;> split <;> split <;> omega

private theorem foldl_onesAdd_cons_comm (w : Nat) (ws : List Nat) (hw : w < 65536)
    (hws : ∀ u ∈ ws, u < 65536) :
    ∀ acc < 65536, (ws ++ [w]).foldl onesAdd acc = (w :: ws).foldl onesAdd acc := by
  induction ws with
  | nil => intro _ _; rfl
  | cons u rest ih =>
    intro acc hacc
    simp only [List.cons_append, List.foldl_cons]
    have hu : u < 65536 := hws u (List.mem_cons_self ..)
    have hrest : ∀ v ∈ rest, v < 65536 := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    rw [ih hrest (onesAdd acc u) (onesAdd_lt acc u hacc hu)]
    simp only [List.foldl_cons, onesAdd_right_comm acc u w hacc hu hw]

private theorem foldl_onesAdd_append_comm (ws1 ws2 : List Nat)
    (h1 : ∀ w ∈ ws1, w < 65536) (h2 : ∀ w ∈ ws2, w < 65536) :
    ∀ acc < 65536, (ws1 ++ ws2).foldl onesAdd acc = (ws2 ++ ws1).foldl onesAdd acc := by
  induction ws1 generalizing ws2 with
  | nil => intro _ _; simp
  | cons w rest ih =>
    intro acc hacc
    have hw : w < 65536 := h1 w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u < 65536 := fun u hu => h1 u (List.mem_cons_of_mem _ hu)
    simp only [List.cons_append, List.foldl_cons]
    rw [ih ws2 hrest h2 (onesAdd acc w) (onesAdd_lt acc w hacc hw)]
    have h12 : ws2 ++ (w :: rest) = (ws2 ++ [w]) ++ rest := by simp [List.append_assoc]
    have hfa := @List.foldl_append _ _ onesAdd acc (ws2 ++ [w]) rest
    rw [h12, hfa]
    have hc := foldl_onesAdd_cons_comm w ws2 hw h2 acc hacc
    simp only [List.foldl_cons] at hc
    rw [hc]
    exact List.foldl_append

private theorem words16_lt (bs : Bytes) : ∀ w ∈ words16 bs, w < 65536 := by
  match bs with
  | [] => intro w hw; cases hw
  | [a] =>
    intro w hw; simp [words16] at hw; subst hw
    have := a.toNat_lt; omega
  | a :: b :: rest =>
    intro w hw; simp [words16] at hw
    rcases hw with rfl | hr
    · have := a.toNat_lt; have := b.toNat_lt; omega
    · exact words16_lt rest w hr

private theorem words16_append_even (xs ys : Bytes) (heven : xs.length % 2 = 0) :
    words16 (xs ++ ys) = words16 xs ++ words16 ys := by
  match xs with
  | [] => rfl
  | [a] => simp at heven
  | a :: b :: rest =>
    simp only [List.cons_append, words16]
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    rw [words16_append_even rest ys hrest]

private theorem beBytes_length (k n : Nat) : (beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

theorem checksumOk_netSwap (net : TcpProtoSpec.Network) (bs : Bytes) :
    checksumOk (netSwap net) bs = checksumOk net bs := by
  unfold checksumOk computedChecksum onesSum
  congr 2
  cases net with
  | ipv4 s d =>
    simp only [netSwap, pseudoHeader, List.append_assoc]
    have h4s : (beBytes 4 s.toNat).length % 2 = 0 := by rw [beBytes_length]
    have h4d : (beBytes 4 d.toNat).length % 2 = 0 := by rw [beBytes_length]
    rw [words16_append_even _ _ h4d, words16_append_even _ _ h4s,
      words16_append_even _ _ h4s, words16_append_even _ _ h4d]
    rw [← List.append_assoc (words16 (beBytes 4 d.toNat)),
      ← List.append_assoc (words16 (beBytes 4 s.toNat))]
    have hfa1 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 4 d.toNat) ++ words16 (beBytes 4 s.toNat))
      (words16 ([0, protocolTcp] ++ (beBytes 2 bs.length ++ zeroChecksumField bs)))
    have hfa2 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 4 s.toNat) ++ words16 (beBytes 4 d.toNat))
      (words16 ([0, protocolTcp] ++ (beBytes 2 bs.length ++ zeroChecksumField bs)))
    rw [hfa1, hfa2]
    have hswap := foldl_onesAdd_append_comm
      (words16 (beBytes 4 d.toNat)) (words16 (beBytes 4 s.toNat))
      (words16_lt _) (words16_lt _) 0 (by decide)
    rw [hswap]
  | ipv6 s d =>
    simp only [netSwap, pseudoHeader, List.append_assoc]
    have h16s : (beBytes 16 s.toNat).length % 2 = 0 := by rw [beBytes_length]
    have h16d : (beBytes 16 d.toNat).length % 2 = 0 := by rw [beBytes_length]
    rw [words16_append_even _ _ h16d, words16_append_even _ _ h16s,
      words16_append_even _ _ h16s, words16_append_even _ _ h16d]
    rw [← List.append_assoc (words16 (beBytes 16 d.toNat)),
      ← List.append_assoc (words16 (beBytes 16 s.toNat))]
    have hfa1 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 16 d.toNat) ++ words16 (beBytes 16 s.toNat))
      (words16 (beBytes 4 bs.length ++ ([0, 0, 0, protocolTcp] ++ zeroChecksumField bs)))
    have hfa2 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 16 s.toNat) ++ words16 (beBytes 16 d.toNat))
      (words16 (beBytes 4 bs.length ++ ([0, 0, 0, protocolTcp] ++ zeroChecksumField bs)))
    rw [hfa1, hfa2]
    have hswap := foldl_onesAdd_append_comm
      (words16 (beBytes 16 d.toNat)) (words16 (beBytes 16 s.toNat))
      (words16_lt _) (words16_lt _) 0 (by decide)
    rw [hswap]

theorem maxSegmentLen_netSwap (net : TcpProtoSpec.Network) :
    maxSegmentLen (netSwap net) = maxSegmentLen net := by
  cases net <;> rfl

theorem received_netSwap {net : TcpProtoSpec.Network} {bs : Bytes} {seg : Segment}
    (h : Received net bs (.accept seg)) :
    Received (netSwap net) bs (.accept seg) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, by rw [maxSegmentLen_netSwap]; exact h2, h3, h4,
    by rw [checksumOk_netSwap]; exact h5, h6, h7, h8⟩

/-- The ECN CE bit TCP reads from the carrier's traffic class, as
`tcpReading.below` reads it. -/
abbrev dgCeBit (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Bool :=
  TcpEffect.dgCe dg

/-! ## `ends_of` and `network inc.pair` alignment -/

theorem ends_of_eq_row_ends {net : fictionet_proto_tcp.segment.Network}
    {srcPort dstPort : U16} {ends : conn.Ends}
    (hnet : NetMatches net ends.network)
    (hs : srcPort = ends.remote_port) (hd : dstPort = ends.local_port) :
    ends_of net srcPort dstPort = ok ends := by
  subst hs; subst hd
  cases ends with
  | mk en lp rp =>
    dsimp only at hnet ⊢
    cases net with
    | V4 s d =>
      cases en with
      | V4 l r => unfold NetMatches at hnet; obtain ⟨rfl, rfl⟩ := hnet; rfl
      | V6 _ _ => exact False.elim hnet
    | V6 s d =>
      cases en with
      | V6 l r => unfold NetMatches at hnet; obtain ⟨rfl, rfl⟩ := hnet; rfl
      | V4 _ _ => exact False.elim hnet

theorem pair_addrs_and_network_of_match
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {ends : conn.Ends}
    (haddr : (∃ a b, src = .V4 a ∧ dst = .V4 b ∧
        net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
        (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
        net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b)))
    (hmatch : NetMatches net ends.network) :
    (endsToPair ends).remoteSocket.address = toAddr src ∧
    (endsToPair ends).localSocket.address = toAddr dst ∧
    network (endsToPair ends) = some (netSwap (TcpSegmentRfc.netOf net)) := by
  rcases haddr with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩
  · cases hne : ends.network with
    | V4 l r =>
      rw [hne] at hmatch; unfold NetMatches at hmatch; obtain ⟨rfl, rfl⟩ := hmatch
      refine ⟨?_, ?_, ?_⟩
      · simp [endsToPair, hne, toAddr, u32_from_be_bv_eq]
      · simp [endsToPair, hne, toAddr, u32_from_be_bv_eq]
      · simp [endsToPair, hne, network, netSwap, TcpSegmentRfc.netOf]
    | V6 _ _ => rw [hne] at hmatch; exact False.elim hmatch
  · cases hne : ends.network with
    | V6 l r =>
      rw [hne] at hmatch; unfold NetMatches at hmatch; obtain ⟨rfl, rfl⟩ := hmatch
      refine ⟨?_, ?_, ?_⟩
      · simp [endsToPair, hne, toAddr, u128_from_be_bv_eq]
      · simp [endsToPair, hne, toAddr, u128_from_be_bv_eq]
      · simp [endsToPair, hne, network, netSwap, TcpSegmentRfc.netOf]
    | V4 _ _ => rw [hne] at hmatch; exact False.elim hmatch
where
  u32_from_be_bv_eq (a : Std.Array U8 4#usize) :
      (core.num.U32.from_be_bytes a).bv =
        BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
    have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
      have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
      exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  u128_from_be_bv_eq (a : Std.Array U8 16#usize) :
      (core.num.U128.from_be_bytes a).bv =
        BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
    have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
      have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
      exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## `timeWait_send_clean`: on any `TimeWait` row under `TcpTopRel`, `send.una = send.max` -/

theorem prefixes_take_snoc {α : Type} (tr : List α) (k : Nat) (e : α)
    (hk : tr[k]? = some e) : (tr.take k, e) ∈ prefixes tr := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ prefixesAux acc xs from
    this [] tr k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons u v ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [prefixesAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [u]) j' hj

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  suffices ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] from
    by simpa [withPrefix] using this [] p
  intro acc xs
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih => simp only [List.cons_append, withPrefixAux]; rw [ih (acc ++ [u])]; simp [List.append_assoc]

private theorem prefixes_append_sub {α : Type} (xs ys : List α) :
    ∃ suf, prefixes (xs ++ ys) = prefixes xs ++ suf := by
  suffices ∀ acc xs, ∃ suf, prefixesAux acc (xs ++ ys) = prefixesAux acc xs ++ suf from
    this [] xs
  intro acc xs
  induction xs generalizing acc with
  | nil => exact ⟨prefixesAux acc ys, by simp [prefixesAux]⟩
  | cons u v ih =>
    obtain ⟨suf, hsuf⟩ := ih (acc ++ [u])
    exact ⟨suf, by simp [prefixesAux, hsuf]⟩

private theorem sentNew_mono {M : Type} (a : Agreed) (xs ys : List (Entry M)) :
    sentNew a xs ≤ sentNew a (xs ++ ys) := by
  obtain ⟨suf, hsuf⟩ := prefixes_append_sub xs ys
  unfold sentNew
  rw [hsuf, List.map_append, List.sum_append]
  omega

private theorem written_append {M : Type} (xs ys : List (Entry M)) :
    written (xs ++ ys) = written xs + written ys := by
  unfold written sendStream
  rw [List.filterMap_append, List.flatten_append, List.length_append]

private theorem written_eq_of_no_send {M : Type} (tr : List (Entry M)) (k : Nat)
    (hns : ∀ j, k ≤ j → ∀ t d u p, tr[j]? ≠ some (.user t (.send d u p))) :
    written tr = written (tr.take k) := by
  conv_lhs => rw [← List.take_append_drop k tr]
  rw [written_append]
  suffices written (tr.drop k) = 0 by omega
  unfold written sendStream
  have hfm : (tr.drop k).filterMap (fun e => match e with | .user _ (.send d _ _) => some d | _ => none) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨e, he, hfm⟩ := List.mem_filterMap.mp hd
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop] at hj
    cases e with
    | user t c =>
      cases c with
      | send d0 u p => exact hns (k + j) (by omega) t d0 u p hj
      | _ => simp at hfm
    | _ => simp at hfm
  change (List.filterMap (fun e => match e with | .user _ (.send d _ _) => some d | _ => none) (tr.drop k)).flatten.length = 0
  rw [hfm]; rfl

/-- Pure `EndpointTraceUntimed` helper: once `ourFinSeq (proj tr) = some fs`,
`written tr ≤ sentNew a tr`. -/
theorem written_le_sentNew_of_endpoint {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handedOff cookie)
    {fs : UInt32} (hof : ourFinSeq (proj tr) = some fs) :
    written tr ≤ sentNew a tr := by
  have hSendAfter := het.send_after_close
  have hFinAfter := het.fin_after_close
  obtain ⟨shape, _⟩ := het
  unfold ourFinSeq at hof
  obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
  have hmem_tx := List.mem_of_find?_eq_some hfind
  have hpr : tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
    have h0 := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0
  have hfin_t : tx.seg.header.flags.fin = true := hpr.1
  have hrst_f : tx.seg.header.flags.rst = false := hpr.2
  obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem_tx
  cases ev with
  | sent tx0 =>
    simp [Event.tx?] at heq; subst heq
    obtain ⟨en, hen, hpr_en⟩ := List.mem_filterMap.mp hev
    cases en with
    | sent tx1 m1 =>
      simp [Entry.event?] at hpr_en; subst hpr_en
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hen
      have hpe := prefixes_take_snoc tr k (.sent tx1 m1) hk
      have ⟨hcl, hsum⟩ := hFinAfter (tr.take k, .sent tx1 m1) hpe hfin_t hrst_f
      dsimp only at hsum
      have hwr : written tr = written (tr.take k) := by
        apply written_eq_of_no_send tr k
        intro j hjk t d u p hj
        have hpe_j := prefixes_take_snoc tr j (.user t (.send d u p)) hj
        have hnc := hSendAfter (tr.take j, .user t (.send d u p)) hpe_j
        have hsub_cl : (tr.take j).any Entry.closeCall = true := by
          obtain ⟨e0, he0_mem, he0_cl⟩ := List.any_eq_true.mp hcl
          obtain ⟨m0, hm0⟩ := List.mem_iff_getElem?.mp he0_mem
          have hm0_lt : m0 < k := by
            have := (List.getElem?_eq_some_iff.mp hm0).1; simp at this; omega
          rw [List.getElem?_take_of_lt hm0_lt] at hm0
          have hm0_j : (tr.take j)[m0]? = some e0 := by
            rw [List.getElem?_take_of_lt (by omega)]; exact hm0
          exact List.any_eq_true.mpr ⟨e0, List.mem_of_getElem? hm0_j, he0_cl⟩
        rw [hsub_cl] at hnc; cases hnc
      have hsn_step : sentNew a (tr.take (k + 1)) = sentNew a (tr.take k) + newOctets a (proj (tr.take k)) tx1.seg := by
        rw [List.take_add_one, hk, Option.toList_some]
        unfold sentNew
        rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
        simp
      have hmono : sentNew a (tr.take (k + 1)) ≤ sentNew a tr := by
        have := sentNew_mono a (tr.take (k + 1)) (tr.drop (k + 1))
        rwa [List.take_append_drop] at this
      omega
    | wire w =>
      simp [Entry.event?] at hpr_en; subst hpr_en
      exact False.elim (shape _ hen)
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr_en
    | _ => simp [Entry.event?] at hpr_en
  | _ => simp [Event.tx?] at heq

theorem withPrefix_take_snoc_ev (p : List Event) (k : Nat) (e : Event)
    (hk : p[k]? = some e) : (p.take k, e) ∈ withPrefix p := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs from
    this [] p k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [withPrefixAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [a]) j' hj

theorem le32_not_lt32_local {a b : UInt32} (h : le32 a b = true) : lt32 b a = false := by
  rw [← TcpProtoSpec.SerialEquivalence.le32_eq] at h
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.le32 TcpProtoSpec.Before.lt32 at h
  unfold TcpProtoSpec.Before.lt32
  cases heq : (a == b) with
  | true =>
    have hab : a = b := beq_iff_eq.mp heq
    subst hab; simp [UInt32.sub_self]
  | false =>
    simp only [heq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : a ≠ b := beq_eq_false_iff_ne.mp heq
    have hadd : (b - a) + (a - b) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub]
      have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
      rw [h0]
      have := a.toBitVec.isLt; have := b.toBitVec.isLt; omega
    have htn := congrArg UInt32.toNat hadd
    rw [UInt32.toNat_add] at htn
    change ((b - a).toNat + (a - b).toNat) % 2 ^ 32 = 0 at htn
    have h1 := (b - a).toBitVec.isLt
    have h2 := (a - b).toBitVec.isLt
    have hgt : ¬ (a - b).toNat < 2 ^ 31 := by omega
    simp only [hgt, decide_false, Bool.and_false]

theorem sndState_snoc_eq (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sndState_iss_snoc_of_some (a : Agreed) (p : List Event) (e : Event) {i : UInt32}
    (h : (sndState a p).iss = some i) :
    (sndState a (p ++ [e])).iss = some i := by
  rw [sndState_snoc_eq]
  unfold sndStep
  cases e with
  | sent t =>
    dsimp only
    by_cases h1 : (t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg) = true
    · simp [h1, h]
    · simp [h1, h]
  | received r =>
    dsimp only
    split <;> (try split) <;> exact h
  | _ => exact h

theorem sentBefore_snoc_sent_skip (a : Agreed) (p : List Event) (tx : Tx)
    (hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a p) tx.seg) = true) (y : UInt32) :
    sentBefore a (p ++ [.sent tx]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only; rw [hskip]; rfl

theorem sentBefore_snoc_sent_nil (a : Agreed) (p : List Event) (tx : Tx)
    (hdn : tx.seg.data = []) (y : UInt32) :
    sentBefore a (p ++ [.sent tx]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  by_cases hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a p) tx.seg) = true
  · simp [hskip]
  · simp [hskip, hdn]

theorem sentBefore_snoc_received_false (a : Agreed) (p : List Event) (r : Rx)
    (hfalse : ∀ z, sentBefore a p z = false) (y : UInt32) :
    sentBefore a (p ++ [.received r]) y = false := by
  have hnil : sentOctets a p = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro h hh
    have h0 := hfalse h.seq
    unfold sentBefore at h0
    have htrue : (sentOctets a p).any (fun x => x.seq == h.seq) = true :=
      List.any_eq_true.mpr ⟨h, hh, beq_self_eq_true h.seq⟩
    rw [htrue] at h0; cases h0
  unfold sentBefore sentOctets at hnil ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnil]
  dsimp only
  split <;> rfl

theorem sentBefore_snoc_other (a : Agreed) (p : List Event) (e : Event)
    (hns : ∀ t, e ≠ .sent t) (hnr : ∀ r, e ≠ .received r) (y : UInt32) :
    sentBefore a (p ++ [e]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent t => exact False.elim (hns t rfl)
  | received r => exact False.elim (hnr r rfl)
  | _ => rfl

section liveTw
variable {B E : Type}
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
variable (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `output.Conn.tick`, `alive.Conn.heard`, and `Tcp.tick_row_for_take` on live `TimeWait` -/

/-- Preservation across `tick` and `heard` on a live `TimeWait` row:
the fields read by TIME-WAIT handoff eligibility and by arrival on
the matched TIME-WAIT row (except `now`, `owes`, `ack_owed`, `changed`,
`cold_mask`, `timers`, `ecn.timer_hold`, `keep_alive_*`, `probes_unanswered`,
`last_heard`, `user_timeout_at`) stays identical. -/
structure TwPreserved (r0 r1 : conn.Conn B E) (now1 : U64) : Prop where
  state : r1.state = conn.State.TimeWait
  now : r1.now = now1
  reports : r1.reports = r0.reports
  generation : r1.generation = r0.generation
  marker : r1.incarnation.wait_v6 = r0.incarnation.wait_v6
  bound : r1.bound = r0.bound
  ends : r1.ends = r0.ends
  send : r1.send = r0.send
  recv : r1.recv = r0.recv
  ts_recent : r1.ts_recent = r0.ts_recent
  recv_cold : r1.recv_cold = r0.recv_cold
  agreed : r1.agreed = r0.agreed
  tos : r1.tos = r0.tos
  hop_limit : r1.hop_limit = r0.hop_limit
  nagle : r1.nagle = r0.nagle
  retrans : r1.retrans = r0.retrans
  user_timeout_ms : r1.user_timeout_ms = r0.user_timeout_ms
  keep_alive_ms : r1.keep_alive_ms = r0.keep_alive_ms
  cc : r1.cc = r0.cc
  opened : r1.opened = r0.opened
  reopen : r1.reopen = r0.reopen
  time_wait : r1.timers.time_wait = r0.timers.time_wait
  sacked : r1.sacked = r0.sacked
  idle : r1.idle = r0.idle
  ack_delay_ms : r1.ack_delay_ms = r0.ack_delay_ms
  challenge : r1.challenge = r0.challenge
  rtt : r1.rtt = r0.rtt
  rtt_config : r1.rtt_config = r0.rtt_config
  congestion : r1.congestion = r0.congestion
  karn : r1.karn = r0.karn
  send_cold : r1.send_cold = r0.send_cold
  last_ack_sent : r1.last_ack_sent = r0.last_ack_sent
  tx_base_sum : r1.tx_base_sum = r0.tx_base_sum
  tx_max_len : r1.tx_max_len = r0.tx_max_len
  reset : r1.reset = r0.reset
  ecn_enabled : r1.ecn.enabled = r0.ecn.enabled
  ecn_ece : r1.ecn.ece_owed = r0.ecn.ece_owed
  ecn_cwr : r1.ecn.cwr_owed = r0.ecn.cwr_owed
  ecn_red : r1.ecn.reduced_until = r0.ecn.reduced_until
  has_rx_ack_window : r1.has_rx_ack_window = r0.has_rx_ack_window
  last_rx_ack_window : r1.last_rx_ack_window = r0.last_rx_ack_window
  probe_answered : r1.probe_answered = r0.probe_answered
  ack_inactive : (r1.ack_owed = false ∧ r1.timers.ack = seq.FAR) ↔
    (r0.ack_owed = false ∧ r0.timers.ack = seq.FAR)
  settings : r1.settings = r0.settings
  send_buffer : r1.send_buffer = r0.send_buffer
  recv_buffer : r1.recv_buffer = r0.recv_buffer
  early : r1.early = r0.early
  tw_at_far : r1.tw_at_far = r0.tw_at_far
  probes_le : r1.probes_unanswered.val ≤ r0.probes_unanswered.val
  retry_since : r1.incarnation.retrans.retry_since = r0.incarnation.retrans.retry_since
  probe_clear : r0.incarnation.keep_alive_owed = .No → r1.incarnation.keep_alive_owed = .No
  /-- The last send time: only a sent segment writes it (`output.rs` `sent`). -/
  last_send : r1.incarnation.last_send = r0.incarnation.last_send
  /-- The ISN state: only planning the first SYN seats it. -/
  isn : r1.incarnation.isn = r0.incarnation.isn
  /-- The pending resend: no TIME-WAIT step writes it. -/
  resend : r1.incarnation.resend = r0.incarnation.resend
  /-- The `COLD_LIMITED` bit: no TIME-WAIT step writes it. -/
  cold_limited : (r1.cold_mask.val &&& conn.COLD_LIMITED.val) = (r0.cold_mask.val &&& conn.COLD_LIMITED.val)
  next_rtt_config : r1.next_rtt_config = r0.next_rtt_config
  orphaned : r1.orphaned = r0.orphaned
  ended : r1.incarnation.ended = r0.incarnation.ended
  listener_port : r1.listener_port = r0.listener_port := by
    first | rfl | assumption
  /-- The flight table: no TIME-WAIT step writes it. -/
  timer_retransmit : r1.timers.retransmit = r0.timers.retransmit := by rfl
  flight : r1.flight = r0.flight

/-- `TwPreserved r0 r1 now1` for a step whose row `r1` keeps every field it
reads by `rfl`, from the state and clock hypotheses in context. -/
macro "tw_preserved" : tactic =>
  `(tactic| (constructor <;> first | assumption | rfl | exact Iff.rfl | exact Nat.le_refl _ | exact Nat.zero_le _ | exact id | exact fun _ => rfl))

theorem TwPreserved.with_clock {B E : Type} {row : conn.Conn B E}
    (now : U64) (owes : Bool) (state : row.state = .TimeWait) :
    TwPreserved row { row with now := now, owes := owes } now := by
  constructor <;> first | exact state | exact Iff.rfl | rfl | exact id

theorem TwPreserved.reopen_scope_eq {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (tw : r0.state = .TimeWait) (seg : arrive.Seg) :
    TcpLayerTier1.timeWaitSynScope r1 seg = TcpLayerTier1.timeWaitSynScope r0 seg := by
  have quiet :
      (!r1.incarnation.ack_owed && decide (r1.incarnation.timers.ack = seq.FAR)) =
        (!r0.incarnation.ack_owed && decide (r0.incarnation.timers.ack = seq.FAR)) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] using pres.ack_inactive
  exact TcpLayerTier1.timeWaitSynScope_congr seg (pres.state.trans tw.symm)
    pres.orphaned quiet pres.recv_buffer pres.send_buffer pres.early pres.sacked pres.send

theorem TwPreserved.reopen_freshness_eq {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (seg : arrive.Seg) (offers : Bool) :
    TcpLayerTier1.timeWaitSynFresh r1 seg offers = TcpLayerTier1.timeWaitSynFresh r0 seg offers :=
  TcpLayerTier1.timeWaitSynFresh_congr seg offers pres.recv pres.agreed pres.ts_recent

theorem tickAck_inactive (owed : Bool) (timer now : U64) :
    let due := decide (timer.val < seq.FAR.val ∧ timer.val ≤ now.val)
    (((if due then true else owed) = false) ∧
      ((if due then seq.FAR else timer) = seq.FAR)) ↔
    (owed = false ∧ timer = seq.FAR) := by
  by_cases due : timer.val < seq.FAR.val ∧ timer.val ≤ now.val
  · have armed : timer ≠ seq.FAR := by
      intro equal
      rw [equal] at due
      exact Nat.lt_irrefl _ due.1
    simp [due, armed]
  · simp [due]

theorem timeWaitFarGuard_false {B E : Type} {row : conn.Conn B E} {now : U64}
    (tw : row.state = .TimeWait) (notDue : isTimeWaitDue row now = false) :
    (decide (now = seq.FAR) && row.tw_at_far) = false := by
  simp only [isTimeWaitDue, tw, Bool.true_and, Bool.or_eq_false_iff] at notDue
  exact notDue.2


/-- A TIME-WAIT row's arrival at the device MTU `mtu` is its open-row receive: the
row is not LISTEN, so the MTU is not read. -/
theorem arrive_row_with_mtu_time_wait_reduce (row live : conn.Conn B E)
    (key : Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network)
    (ce twOffers : Bool) (now : U64) (mtu : U32)
    (time : row.now = now) (state : live.incarnation.state = .TimeWait)
    (notDue : isTimeWaitDue live now = false)
    (tick : (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now.val)
      then output.Conn.tick iR iM eR eM { row with now := now } now
      else ok { row with now := now }) = ok live) :
    arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce twOffers now mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_with iR iM eR eM live decoded seg bytes ce twOffers) := by
  simp only [TcpEffect.arrive_row_with_mtu_eq]
  have clock : (if now > row.now then ok now else ok row.now) = ok now := by
    rw [time]; simp
  rw [clock, bind_ok, TcpLayerTier1.reached_eq_set_first, bind_ok, tick, bind_ok, state]
  simp only [timeWaitFarGuard_false state notDue, Bool.false_eq_true, ↓reduceIte]

/-- `arrive_row_with_mtu_time_wait_reduce` at MTU 0. -/
theorem arrive_row_with_time_wait_reduce (row live : conn.Conn B E)
    (key : Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network)
    (ce twOffers : Bool) (now : U64)
    (time : row.now = now) (state : live.incarnation.state = .TimeWait)
    (notDue : isTimeWaitDue live now = false)
    (tick : (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now.val)
      then output.Conn.tick iR iM eR eM { row with now := now } now
      else ok { row with now := now }) = ok live) :
    arrive_row_with iR iM eR eM row key micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce twOffers now =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_with iR iM eR eM live decoded seg bytes ce twOffers) :=
  arrive_row_with_mtu_time_wait_reduce iR iM eR eM row live key decoded seg bytes net ce twOffers now
    0#u32 time state notDue tick

end liveTw
/-- An eligible donor has no protocol reply left in its queue. -/
theorem timeWaitScope_no_owed {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (tw : row.state = .TimeWait)
    (seg : arrive.Seg) (eligible : TcpLayerTier1.timeWaitSynScope row seg = true)
    (sent : row.send.iss.val < row.send.next.val) :
    owedReplies inc.agreed inc.proto = [] := by
  have four : HasFourTuple row.state := by rw [tw]; trivial
  have quiet := (TcpLayerTier1.timeWaitSynScope_ack_inactive eligible).1
  cases read : owedReplies inc.agreed inc.proto with
  | nil => rfl
  | cons head tail =>
    have member : head ∈ owedReplies inc.agreed inc.proto := by rw [read]; exact List.mem_cons_self ..
    rcases matched.owed_sync four head member with ⟨_, _, owed, _⟩ | ⟨_, owed, -⟩ | ⟨_, equal⟩
    · rw [quiet] at owed; cases owed
    · rw [quiet] at owed; cases owed
    · rw [equal] at sent; omega

variable {M Bf Rn Rw Ow : Type}

/-- The inactive ACK timer of an eligible donor means every required ACK
was already sent. -/
theorem timeWaitScope_ack_history
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (dueInv : DueInv deviceMtu mem laws s cs l) (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (seg : arrive.Seg) (eligible : TcpLayerTier1.timeWaitSynScope row seg = true) :
    ∀ idx rx, inc.proto[idx]? = some (.received rx) →
    needsAck inc.agreed (inc.proto.take idx) rx = true →
    ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
      acksRx inc.agreed (inc.proto.take idx) rx tx = true := by
  intro idx rx read needs
  by_contra missing
  have noAck : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
    intro k tx after sent
    cases accepted : acksRx inc.agreed (inc.proto.take idx) rx tx
    · rfl
    · exact False.elim (missing ⟨k, tx, after, sent, accepted⟩)
  obtain ⟨quiet, unarmed⟩ := TcpLayerTier1.timeWaitSynScope_ack_inactive eligible
  obtain ⟨_, _, _, due⟩ := dueInv.ack_deadline_armed i row inc idx rx active read needs noAck
  simp [quiet, unarmed] at due

end TcpLayerTopCloseArriveCommon
