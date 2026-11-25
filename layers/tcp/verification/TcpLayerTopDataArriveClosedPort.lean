import TcpLayerTopDataHostBurst
import TcpLayerTopDataArrivePrep
import TcpLayerDispatch

/-! # Closed-port arrival helpers (`TcpLayerTopDataArriveClosedPort`)

Pure, 2G/2H-independent building blocks for the closed-port path reached in
`Tcp.take_general` when `tick_row_for_take` closes an open data row and
`Tcp.find_for` returns `none`:
* `hostReads_snoc_closed`: preserves `HostReads` under appending
  `HostEv.closed t arr reply` with `cs` unchanged.
* `owedBaseSeg`, `owedSentSeg`, `owedBytes`, `owed_encodes`, `owed_rstFormOk`,
  `owedItemMatches_of_closed_reply`: wire encoding, RFC 9293 §3.5.2 `RstFormOk`,
  and `OwedItemMatches` for closed-port resets.
* `tcp_owe_exact`: exact ring-buffer update spec for `Tcp.owe` (both `.None`
  and non-`.None` when `owed_len < cap`).
* `hostQueueInv_snoc_closed_none`, `hostQueueInv_snoc_closedOwe`: preserves
  `HostQueueInv` across closed-port RST discard and closed-port reset queueing.
* `find_for_none_no_tcb_no_listen`: `Tcp.find_for = ok none` + `RowsInv`
  implies `pair ∉ (held cs (toHostLog l)).tcbs` and no listening record takes
  `pair` (discharging `Lookup.Dispatch ... (.closed ...)` without depending on
  `slot_wf` tuple arity).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataArrivePrep
open TcpLayerTopDataHostBurst

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveClosedPort

open TcpLayerArrive (ok_inj bind_ok_inv add_ok)
open TcpLayerAcceptable (ok_of_spec)

/-! ## `HostReads` preservation under `HostEv.closed` -/

theorem names_snoc_closed {Message : Type} (log : List (HostEv Message))
    (t : Nat) (arr : Arriving) (reply : Option (Segment × Bytes)) :
    names (log ++ [.closed t arr reply]) = names log := by
  induction log with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp only [List.cons_append, names, ih]

theorem subLog_snoc_closed {Message : Type} (nm : Nat) (log : List (HostEv Message))
    (t : Nat) (arr : Arriving) (reply : Option (Segment × Bytes)) :
    subLog nm (log ++ [.closed t arr reply]) = subLog nm log := by
  induction log with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | conn nm' x =>
      simp only [List.cons_append, subLog]
      split <;> simp [ih]
    | _ => simp only [List.cons_append, subLog, ih]

theorem awaitsAt_snoc_closed {Message : Type} (nm : Nat) (log : List (HostEv Message))
    (t : Nat) (arr : Arriving) (reply : Option (Segment × Bytes)) :
    awaitsAt nm (log ++ [.closed t arr reply]) = awaitsAt nm log := by
  unfold awaitsAt
  rw [subLog_snoc_closed]

private theorem recordAt_snoc_closed {Message : Type} (cs : Nat → List (Inc Message))
    (log : List (HostEv Message)) (nm t : Nat) (arr : Arriving)
    (reply : Option (Segment × Bytes)) :
    recordAt cs (log ++ [.closed t arr reply]) nm = recordAt cs log nm := by
  unfold recordAt stateOf
  rw [subLog_snoc_closed, awaitsAt_snoc_closed]

theorem hostReads_snoc_closed {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {t : Nat} {arr : Arriving} {reply : Option (Segment × Bytes)}
    (hR : HostReads cfgOf secret tolPpm cfg log cs)
    (htime : ∀ e ∈ log, ∀ te, e.time = some te → te ≤ t)
    (hev : EvOk cs log (.closed t arr reply)) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.closed t arr reply]) cs := by
  refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [names_snoc_closed] at hnm
    rw [subLog_snoc_closed]
    exact hR.1 nm hnm
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hR.2.1 i e hi
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
      cases hdiff : i - log.length with
      | zero =>
        rw [hdiff] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have hieq : i = log.length := by omega
        subst hieq
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hev
      | succ k =>
        rw [hdiff] at hi
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at hi
        cases hi
  · refine ⟨?_, ?_⟩
    · intro i nm x hi hopen j hj x'
      have hlt : i < log.length := by
        by_contra hge
        rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
        cases hdiff : i - log.length with
        | zero => rw [hdiff] at hi; simp at hi
        | succ k => rw [hdiff] at hi; simp at hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
      exact hR.2.2.1.1 i nm x hi hopen j hj x'
    · intro i t0 l0 la hi
      have hlt : i < log.length := by
        by_contra hge
        rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
        cases hdiff : i - log.length with
        | zero => rw [hdiff] at hi; simp at hi
        | succ k => rw [hdiff] at hi; simp at hi
      rw [List.getElem?_append_left hlt] at hi
      simpa only [List.take_append_of_le_length (Nat.le_of_lt hlt)] using
        hR.2.2.1.2 i t0 l0 la hi
  · intro i nm1 nm2 p hne hp1 hp2
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 hp2
      exact hR.2.2.2.1 i nm1 nm2 p hne hp1 hp2
    · have htake : (log ++ [HostEv.closed t arr reply]).take i = log ++ [HostEv.closed t arr reply] :=
        List.take_of_length_le (by simp; omega)
      rw [htake, recordAt_snoc_closed] at hp1
      rw [htake, recordAt_snoc_closed] at hp2
      have hp1' : p ∈ (recordAt cs (log.take log.length) nm1).tcbs := by rwa [List.take_length]
      have hp2' : p ∈ (recordAt cs (log.take log.length) nm2).tcbs := by rwa [List.take_length]
      exact hR.2.2.2.1 log.length nm1 nm2 p hne hp1' hp2'
  · intro i nm x t0 l0 b0 r0 p hi hact hpair nm' hne
    have hlt : i < log.length := by
      by_contra hge
      rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
      cases hdiff : i - log.length with
      | zero => rw [hdiff] at hi; simp at hi
      | succ k => rw [hdiff] at hi; simp at hi
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpair ⊢
    exact hR.2.2.2.2.1 i nm x t0 l0 b0 r0 p hi hact hpair nm' hne
  · intro i nm1 nm2 aw1 aw2 hne haw1 haw2
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at haw1 haw2
      exact hR.2.2.2.2.2.1 i nm1 nm2 aw1 aw2 hne haw1 haw2
    · have htake : (log ++ [HostEv.closed t arr reply]).take i =
          log ++ [HostEv.closed t arr reply] :=
        List.take_of_length_le (by simp; omega)
      rw [htake, recordAt_snoc_closed] at haw1
      rw [htake, recordAt_snoc_closed] at haw2
      have haw1' : aw1 ∈ (recordAt cs (log.take log.length) nm1).listening := by
        rwa [List.take_length]
      have haw2' : aw2 ∈ (recordAt cs (log.take log.length) nm2).listening := by
        rwa [List.take_length]
      exact hR.2.2.2.2.2.1 log.length nm1 nm2 aw1 aw2 hne haw1' haw2'
  · intro nm hnm idx c hget hend hnext
    rw [names_snoc_closed] at hnm
    have hrec := hR.1 nm hnm
    have hk : 1 ≤ ((cs nm).take (idx + 1)).foldl
        (fun acc x => acc + x.own.length) 0 :=
      foldl_own_length_pos_of_ended hrec.1 hrec.2.1 hget hend
    have hle : ((cs nm).take (idx + 1)).foldl
        (fun acc x => acc + x.own.length) 0 ≤ (subLog nm log).length := by
      rw [foldl_own_length_eq, Nat.zero_add]
      have hm := congrArg List.length hrec.2.2.2.2.2.1
      simp only [List.length_map] at hm
      rw [hm]
      conv_rhs => rw [← List.take_append_drop (idx + 1) (cs nm)]
      simp only [List.map_append, List.flatten_append, List.length_append]
      omega
    dsimp only
    rw [hostPrefixAt_append_left nm log [HostEv.closed t arr reply] _ hk hle]
    exact hR.2.2.2.2.2.2.1 nm hnm idx c hget hend hnext
  · rw [List.pairwise_append]
    refine ⟨hR.2.2.2.2.2.2.2, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    rw [List.mem_singleton] at hb; subst hb
    simp only [HostEv.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

/-! ## Wire encoding, `RstFormOk`, and `OwedItemMatches` for closed-port resets -/

def owedBaseSeg (o : Owed) : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := UInt16.ofNat o.ends.local_port.val
        dstPort := UInt16.ofNat o.ends.remote_port.val
        seq := UInt32.ofNat o.seq.val
        ack := UInt32.ofNat o.ack.val
        dataOffset := 5
        reserved := 0
        flags := TcpProtoSpec.Flags.ofNat o.flags.val
        window := 0
        checksum := 0
        urgent := 0 }
    options := []
    data := [] }

def owedSentSeg (o : Owed) : TcpProtoSpec.Segment :=
  TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf o.ends.network) (owedBaseSeg o)

def owedBytes (o : Owed) : TcpProtoSpec.Bytes :=
  TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf o.ends.network) (owedBaseSeg o)

theorem owed_encodes (o : Owed) :
    TcpProtoSpec.Encodes (TcpSegmentRfc.netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
  have hus20 : 20 ≤ Usize.max := by
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  let buf : Slice U8 := Slice.from (List.replicate 20 0#u8)
    (by rw [List.length_replicate]; exact hus20)
  let outgoing : fictionet_proto_tcp.segment.Outgoing :=
    { source_port := o.ends.local_port
      destination_port := o.ends.remote_port
      sequence := o.seq
      acknowledgment := o.ack
      flags := o.flags
      window := 0#u16
      urgent := 0#u16
      options :=
        { mss := none, window_scale := none, timestamps := none,
          sack_permitted := .No,
          sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
          sack_len := 0#u8 } }
  have hemp : (tcpOcts ((Std.Array.empty U8).to_slice).val) =
      TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [tcpOcts, Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  obtain ⟨⟨b, out'⟩, _, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
    (Std.Array.empty U8).to_slice fictionet_proto_tcp.segment.FIXED_LEN buf [] hemp
    (fun _ hx => by simp at hx)
  have hfix : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hdrop : buf.val.drop 20 = [] := by
    rw [List.drop_eq_nil_iff]; simp [buf]
  cases b with
  | false =>
    exfalso
    simp only [outgoing, hfix, hdrop, List.nil_append, List.map_nil, List.length_nil,
      Nat.lt_irrefl, ↓reduceIte] at hm
    apply hm.2
    refine ⟨by simp [buf, Slice.length], by decide, ?_, ?_, ?_⟩
    · exact ⟨fun _ hx => by simp at hx, by decide⟩
    · decide
    · cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
  | true =>
    simp only [outgoing, hfix, hdrop, List.nil_append, List.map_nil, Nat.lt_irrefl,
      ↓reduceIte] at hm
    obtain ⟨-, henc_eq, henc⟩ := hm
    change tcpOcts out'.val = owedBytes o at henc_eq
    change TcpProtoSpec.Encodes (TcpSegmentRfc.netOf o.ends.network) (owedSentSeg o)
      (tcpOcts out'.val) at henc
    rwa [← henc_eq]

theorem owed_rstFormOk (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (o : Owed)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hports : UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort)
    (howed : match rep with
      | .None => False
      | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
      | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) :
    TcpProtoSpec.RstFormOk s_in (owedSentSeg o) := by
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'
  obtain rfl := ok_inj hrep'
  have hsame := TcpProtoSpec.WireRoundTrip.sent_same (TcpSegmentRfc.netOf o.ends.network) (owedBaseSeg o)
  obtain ⟨-, -, hsp, hdp, hsq, hak, hfl, -, -, -⟩ := hsame
  change (owedSentSeg o).header.srcPort = UInt16.ofNat o.ends.local_port.val at hsp
  change (owedSentSeg o).header.dstPort = UInt16.ofNat o.ends.remote_port.val at hdp
  change (owedSentSeg o).header.seq = UInt32.ofNat o.seq.val at hsq
  change (owedSentSeg o).header.ack = UInt32.ofNat o.ack.val at hak
  change (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat o.flags.val at hfl
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha; subst e
    obtain ⟨h1, -, h3⟩ := howed
    have hfl' : (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha; subst e
    obtain ⟨h1, h2, h3⟩ := howed
    have hfl' : (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST, arrive.ACK, UScalar.val_or]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

private theorem encode_sent_eq (net : TcpProtoSpec.Network) (s : TcpProtoSpec.Segment) :
    TcpProtoSpec.WireRoundTrip.encode net (TcpProtoSpec.WireRoundTrip.sent net s) =
      TcpProtoSpec.WireRoundTrip.encode net s := by
  have hframe : ∀ c, TcpProtoSpec.WireRoundTrip.frame (TcpProtoSpec.WireRoundTrip.sent net s) c =
      TcpProtoSpec.WireRoundTrip.frame s c := fun _ => rfl
  have hraw : TcpProtoSpec.WireRoundTrip.raw (TcpProtoSpec.WireRoundTrip.sent net s) =
      TcpProtoSpec.WireRoundTrip.raw s := by
    unfold TcpProtoSpec.WireRoundTrip.raw
    rw [hframe 0]; rfl
  have hchk : TcpProtoSpec.WireRoundTrip.checksumOf net (TcpProtoSpec.WireRoundTrip.sent net s) =
      TcpProtoSpec.WireRoundTrip.checksumOf net s := by
    unfold TcpProtoSpec.WireRoundTrip.checksumOf
    rw [hraw]
  unfold TcpProtoSpec.WireRoundTrip.encode
  rw [hchk, hframe]; rfl

theorem owedItemMatches_of_closed_reply (o : Owed) (arr : Arriving)
    (htos : o.tos = 0#u8) (hhop : o.hop_limit = none) (hts : o.ts_present = false)
    (hdest : arr.destination = match o.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv)
    (hsrc : arr.source = match o.ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv) :
    OwedItemMatches o (.reply arr (owedSentSeg o) (owedBytes o)) := by
  unfold OwedItemMatches
  dsimp only
  refine ⟨hdest, hsrc, htos, hhop, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hts]; rfl, ?_, ?_⟩
  · cases hnet : o.ends.network with
    | V4 l r =>
      simpa only [owedBytes, owedSentSeg, hnet, TcpSegmentRfc.netOf] using
        (encode_sent_eq (TcpProtoSpec.Network.ipv4 l.bv r.bv) (owedBaseSeg o)).symm
    | V6 l r =>
      simpa only [owedBytes, owedSentSeg, hnet, TcpSegmentRfc.netOf] using
        (encode_sent_eq (TcpProtoSpec.Network.ipv6 l.bv r.bv) (owedBaseSeg o)).symm
  · cases hnet : o.ends.network with
    | V4 l r =>
      have h := owed_encodes o
      simp only [hnet, TcpSegmentRfc.netOf] at h
      exact h
    | V6 l r =>
      have h := owed_encodes o
      simp only [hnet, TcpSegmentRfc.netOf] at h
      exact h

/-! ## Exact `Tcp.owe` spec & `HostQueueInv` preservation -/

private theorem mod_add_ne_local {cap st k len : Nat} (hst : st < cap)
    (hk : k < len) (hlen : len < cap) :
    (st + k) % cap ≠ (st + len) % cap := by
  intro heq
  have h1 : (st + k) % cap = if st + k < cap then st + k else st + k - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (st + len) % cap = if st + len < cap then st + len else st + len - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split at heq <;> split at heq <;> omega

theorem tcp_owe_none_exact {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends)
    (tos : U8) (hop_limit : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32) :
    ∃ s', Tcp.owe_with_ts mem s ends .None tos hop_limit ts_present ts_val ts_ecr = ok s' ∧
      s' = { s with owed := s'.owed } ∧
      (owedLaw laws).view s'.owed = (owedLaw laws).view s.owed := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  simp only [hmut, bind_ok, uncurry_apply_pair]
  by_cases hfull : s.owed_len >= Slice.len ((owedLaw laws).view s.owed)
  · simp only [hfull, ↓reduceIte]
    exact ⟨_, rfl, rfl, hback _ rfl⟩
  · simp only [hfull, ↓reduceIte]
    exact ⟨_, rfl, rfl, hback _ rfl⟩

theorem tcp_owe_push_exact {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (rep : arrive.Reply)
    (tos : U8) (hop_limit : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (hne : rep ≠ .None)
    (_hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hlen_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hstart_lt : s.owed_start.val < ((owedLaw laws).view s.owed).length) :
    ∃ (s' : Tcp M Bf Rn Rw Ow) (o : Owed),
      Tcp.owe_with_ts mem s ends rep tos hop_limit ts_present ts_val ts_ecr = ok s' ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      s'.owed_len.val = s.owed_len.val + 1 ∧
      ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length ∧
      o.ends = ends ∧ o.tos = tos ∧ o.hop_limit = hop_limit ∧
      o.ts_present = ts_present ∧ o.ts_val = ts_val ∧ o.ts_ecr = ts_ecr ∧
      (match rep with
        | .None => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) ∧
      (∀ k, k < s.owed_len.val →
        let cap := ((owedLaw laws).view s.owed).length
        ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % cap]? =
          ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % cap]?) ∧
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
        ((owedLaw laws).view s.owed).length]? = some o := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  simp only [hmut, bind_ok, uncurry_apply_pair]
  set places := (owedLaw laws).view s.owed
  set cap := places.length
  have hnot : ¬ (s.owed_len >= Slice.len places) := by
    intro hge; have : (Slice.len places).val ≤ s.owed_len.val := hge
    rw [Slice.len_val] at this; omega
  simp only [hnot, ↓reduceIte]
  have hus_eq : UScalar.max .Usize = Usize.max := by
    rw [Usize.max_def]; simp only [UScalar.max]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]
  have hsum_le : s.owed_start.val + s.owed_len.val ≤ UScalar.max .Usize := by
    rw [hus_eq]; omega
  obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) hsum_le)
  have hmod : ∃ at1, (if at0 >= Slice.len places then at0 - Slice.len places else ok at0) = ok at1 ∧
      at1.val = (s.owed_start.val + s.owed_len.val) % cap ∧ at1.val < cap := by
    by_cases hge : at0 >= Slice.len places
    · simp only [hge, ↓reduceIte]
      have hge' : cap ≤ at0.val := by
        have : (Slice.len places).val ≤ at0.val := hge
        rwa [Slice.len_val] at this
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec
        (UScalar.sub_spec (x := at0) (y := Slice.len places) (by rw [Slice.len_val]; exact hge'))
      refine ⟨at1, hat1, ?_, ?_⟩
      · rw [hat1v.1, Slice.len_val, hat0v]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [hat1v.1, Slice.len_val]; omega
    · simp only [hge, ↓reduceIte]
      have hlt' : at0.val < cap := by
        have : ¬ (Slice.len places).val ≤ at0.val := hge
        rw [Slice.len_val] at this; omega
      exact ⟨at0, rfl, by rw [hat0v, Nat.mod_eq_of_lt (by omega)], hlt'⟩
  obtain ⟨at1, hat1, hat1m, hat1_lt⟩ := hmod
  have h1v : (1#usize).val = 1 := rfl
  obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec
    (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
      (by rw [hus_eq, h1v]; omega))
  have finish : ∀ (o : Owed) (places1 : Slice Owed),
      Slice.update places at1 o = ok places1 →
      ((owedLaw laws).view (back places1)).length = cap ∧
      (∀ k, k < s.owed_len.val →
        ((owedLaw laws).view (back places1)).val[(s.owed_start.val + k) % cap]? =
          places.val[(s.owed_start.val + k) % cap]?) ∧
      ((owedLaw laws).view (back places1)).val[(s.owed_start.val + s.owed_len.val) % cap]? = some o := by
    intro o places1 hupd
    obtain ⟨p1', hp1', hp1'v⟩ := ok_of_spec (Slice.update_spec places at1 o hat1_lt)
    rw [hupd] at hp1'; obtain rfl := ok_inj hp1'
    have hlen_p1 : places1.length = cap := by
      simp [cap, Slice.length, hp1'v]
    have hv : (owedLaw laws).view (back places1) = places1 := hback places1 hlen_p1
    have hvp : ((owedLaw laws).view (back places1)).val = places.val.set at1.val o := by
      rw [hv, hp1'v]; simp [Slice.set, Slice.setAtNat]
    refine ⟨by rw [hv]; exact hlen_p1, ?_, ?_⟩
    · intro k hk
      have hne_idx : (s.owed_start.val + k) % cap ≠ at1.val := by
        rw [hat1m]; exact mod_add_ne_local hstart_lt hk hlen_lt
      rw [hvp, List.getElem?_set_ne (Ne.symm hne_idx)]
    · rw [hvp, ← hat1m, List.getElem?_set_self hat1_lt]
  cases rep with
  | None => exact absurd rfl hne
  | Reset sq =>
    let o : Owed :=
      { ends, seq := sq, ack := 0#u32, flags := arrive.RST,
        tos, hop_limit, ts_present, ts_val, ts_ecr }
    obtain ⟨pl1, hpl1, -⟩ := ok_of_spec (Slice.update_spec places at1 o hat1_lt)
    have hfin := finish o pl1 hpl1
    dsimp only [o] at hpl1
    simp only [hat0, hat1, hpl1, hlen1, bind_ok]
    exact ⟨{ s with owed := back pl1, owed_len := len1 }, o, rfl, rfl,
      by dsimp only; rw [hlen1v, h1v], hfin.1,
      rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hfin.2.1, hfin.2.2⟩
  | ResetAck ak =>
    let o : Owed :=
      { ends, seq := 0#u32, ack := ak, flags := arrive.RST ||| arrive.ACK,
        tos, hop_limit, ts_present, ts_val, ts_ecr }
    obtain ⟨pl1, hpl1, -⟩ := ok_of_spec (Slice.update_spec places at1 o hat1_lt)
    have hfin := finish o pl1 hpl1
    dsimp only [o] at hpl1
    simp only [lift, hat0, hat1, hpl1, hlen1, bind_ok]
    exact ⟨{ s with owed := back pl1, owed_len := len1 }, o, rfl, rfl,
      by dsimp only; rw [hlen1v, h1v], hfin.1,
      rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hfin.2.1, hfin.2.2⟩

theorem hostQueueInv_snoc_closed_none {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l)
    (hs' : s' = { s with owed := s'.owed })
    (hview : (owedLaw laws).view s'.owed = (owedLaw laws).view s.owed)
    (t : Nat) (arr : Arriving) :
    HostQueueInv mem laws s' (l ++ [.host (.closed t arr none)]) := by
  have hslot_eq : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hs']
  obtain ⟨ost, host, hlen, hent, hnd, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hpp, hpiff⟩ := hq.pending_reports_match
  have host' : owedState (l ++ [.host (.closed t arr none)]) = some ost :=
    owedState_snoc_host host rfl
  have hprs' : pendingReports (l ++ [.host (.closed t arr none)]) = some prs :=
    pendingReports_snoc_host hprs
  refine
    { owed_match := ⟨ost, host', by rw [hs']; exact hlen, ?_, hnd, ?_, ?_⟩
      deferred_rows_sync := fun ⟨i, row, h1, h2, h3⟩ => by
        rw [hs']; exact hq.deferred_rows_sync ⟨i, row, (hslot_eq i row).mp h1, h2, h3⟩
      deferred_row_logged := fun i row h1 h2 h3 => by
        rw [hs']
        exact List.mem_append_left _ (hq.deferred_row_logged i row ((hslot_eq i row).mp h1) h2 h3)
      deferred_owed_imp := by rw [hs']; exact hq.deferred_owed_imp
      deferred_mask_bits := by rw [hs']; exact hq.deferred_mask_bits
      deferred_at_far := by rw [hs']; exact hq.deferred_at_far
      reports_owed_sound := fun h0 i row h1 => by
        rw [hs'] at h0; exact hq.reports_owed_sound h0 i row ((hslot_eq i row).mp h1)
      advice_owed_sound := fun h0 i row h1 => by
        rw [hs'] at h0; exact hq.advice_owed_sound h0 i row ((hslot_eq i row).mp h1)
      pending_reports_match := ⟨prs, hprs', hpnd,
        fun i row h1 => hpp i row ((hslot_eq i row).mp h1),
        fun nm r => by
          rw [hpiff]
          constructor
          · rintro ⟨i, row, h1, h2, h3⟩; exact ⟨i, row, (hslot_eq i row).mpr h1, h2, h3⟩
          · rintro ⟨i, row, h1, h2, h3⟩; exact ⟨i, row, (hslot_eq i row).mp h1, h2, h3⟩⟩ }
  · intro k hk
    rw [hs'] at hk ⊢
    rw [hview]
    exact hent k hk
  · intro nm entry hm
    obtain ⟨i, row, e0, sq, tos, hop, tsp, tsv, tse, h1, h2, h3, h4⟩ := hab1 nm entry hm
    exact ⟨i, row, e0, sq, tos, hop, tsp, tsv, tse, (hslot_eq i row).mpr h1, h2, h3, h4⟩
  · intro i row e0 sq tos hop tsp tsv tse h1 h2
    exact hab2 i row e0 sq tos hop tsp tsv tse ((hslot_eq i row).mp h1) h2

theorem hostQueueInv_snoc_closedOwe {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l)
    (hs' : s' = { s with owed := s'.owed, owed_len := s'.owed_len })
    (hlen' : s'.owed_len.val = s.owed_len.val + 1)
    (hcap' : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (o : Owed) (t : Nat) (arr : Arriving)
    (hold : ∀ k, k < s.owed_len.val →
      let cap := ((owedLaw laws).view s.owed).length
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % cap]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % cap]?)
    (hnew : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some o)
    (hmatch : OwedItemMatches o (.reply arr (owedSentSeg o) (owedBytes o))) :
    HostQueueInv mem laws s' (l ++ [.closedOwe t arr (owedSentSeg o) (owedBytes o)]) := by
  have hslot_eq : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hs']
  obtain ⟨ost, host, hlen, hent, hnd, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hpp, hpiff⟩ := hq.pending_reports_match
  let ev : CallsEv Msg := .closedOwe t arr (owedSentSeg o) (owedBytes o)
  let qentry : QueuedReply := .reply arr (owedSentSeg o) (owedBytes o)
  have host' : owedState (l ++ [ev]) = some { ost with replies := ost.replies ++ [qentry] } := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    rfl
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    rfl
  have hst_eq : s'.owed_start = s.owed_start := by rw [hs']
  refine
    { owed_match := ⟨{ ost with replies := ost.replies ++ [qentry] }, host',
        by simp [hlen, hlen'], ?_, hnd, ?_, ?_⟩
      deferred_rows_sync := fun ⟨i, row, h1, h2, h3⟩ => by
        rw [hs']; exact hq.deferred_rows_sync ⟨i, row, (hslot_eq i row).mp h1, h2, h3⟩
      deferred_row_logged := fun i row h1 h2 h3 => by
        rw [hs']
        exact List.mem_append_left _ (hq.deferred_row_logged i row ((hslot_eq i row).mp h1) h2 h3)
      deferred_owed_imp := fun hd => by
        have : 0 < s.owed_len.val := hq.deferred_owed_imp (by rw [hs'] at hd; exact hd)
        omega
      deferred_mask_bits := by rw [hs']; exact hq.deferred_mask_bits
      deferred_at_far := by rw [hs']; exact hq.deferred_at_far
      reports_owed_sound := fun h0 i row h1 => by
        rw [hs'] at h0; exact hq.reports_owed_sound h0 i row ((hslot_eq i row).mp h1)
      advice_owed_sound := fun h0 i row h1 => by
        rw [hs'] at h0; exact hq.advice_owed_sound h0 i row ((hslot_eq i row).mp h1)
      pending_reports_match := ⟨prs, hprs', hpnd,
        fun i row h1 => hpp i row ((hslot_eq i row).mp h1),
        fun nm r => by
          rw [hpiff]
          constructor
          · rintro ⟨i, row, h1, h2, h3⟩; exact ⟨i, row, (hslot_eq i row).mpr h1, h2, h3⟩
          · rintro ⟨i, row, h1, h2, h3⟩; exact ⟨i, row, (hslot_eq i row).mp h1, h2, h3⟩⟩ }
  · intro k hk
    dsimp only
    rw [hcap', hst_eq]
    by_cases hlt : k < s.owed_len.val
    · rw [hold k hlt, List.getElem?_append_left (by omega)]
      exact hent k hlt
    · have hkeq : k = s.owed_len.val := by omega
      subst hkeq
      refine ⟨o, qentry, hnew, ?_, hmatch⟩
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
  · intro nm entry hm
    obtain ⟨i, row, e0, sq, tos, hop, tsp, tsv, tse, h1, h2, h3, h4⟩ := hab1 nm entry hm
    exact ⟨i, row, e0, sq, tos, hop, tsp, tsv, tse, (hslot_eq i row).mpr h1, h2, h3, h4⟩
  · intro i row e0 sq tos hop tsp tsv tse h1 h2
    exact hab2 i row e0 sq tos hop tsp tsv tse ((hslot_eq i row).mp h1) h2

/-! ## `Tcp.find_for = ok none` -> `pair ∉ tcbs` and no listener takes `pair` -/

private theorem matches_peer_eq_matches_row {Bf Rn : Type}
    (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    matches_peer row net sp dp = matches_row row ends := by
  unfold matches_peer matches_peer_early matches_row
  cases hst : row.state with
  | Closed => simp [bind_ok]
  | Listen =>
    unfold ends_of at hends
    cases net <;> simp only [ok.injEq] at hends <;> subst hends <;>
      cases row.bound <;> simp [bound_to, bound_to_peer, bind_ok]
  | SynSent =>
    unfold ends_of at hends
    cases net <;> simp only [ok.injEq] at hends <;> subst hends <;>
      cases hne : row.ends.network <;>
      by_cases hlp : row.ends.local_port = dp <;>
      by_cases hrp : row.ends.remote_port = sp <;>
      simp [same_ends, hne, hlp, hrp, bind_ok]
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    unfold ends_of at hends
    cases net <;> simp only [ok.injEq] at hends <;> subst hends <;>
      cases hne : row.ends.network <;>
      by_cases hlp : row.ends.local_port = dp <;>
      by_cases hrp : row.ends.remote_port = sp <;>
      simp [same_ends, hne, hlp, hrp, bind_ok]

private theorem find_for_loop_none_all_no {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize) :
    ∀ (fuel : Nat) (cur : Usize), count.val - cur.val ≤ fuel →
      Tcp.find_for_loop mem t net sp dp count count cur = ok none →
      ∀ i : Usize, cur.val ≤ i.val → i.val < count.val →
        ∀ row : conn.Conn Bf Rn,
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (some row) →
          matches_peer row net sp dp = ok .No
  | 0, cur, hfuel, _, i, hi1, hi2, _, _ => by omega
  | fuel + 1, cur, hfuel, hloop, i, hi1, hi2, row, hrow => by
    unfold Tcp.find_for_loop at hloop
    have hlt : cur < count := by show cur.val < count.val; omega
    simp only [hlt, ↓reduceIte] at hloop
    obtain ⟨o, ho, hloop⟩ := bind_ok_inv hloop
    cases o with
    | none =>
      obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
      have hcur1v := add_ok cur 1#usize cur1 hcur1
      by_cases heq : i = cur
      · subst heq; rw [hrow] at ho; cases ok_inj ho
      · have hne : i.val ≠ cur.val := fun h => heq (UScalar.eq_of_val_eq h)
        exact find_for_loop_none_all_no mem t net sp dp count fuel cur1
          (by simp at hcur1v; omega) hloop i (by simp at hcur1v; omega) hi2 row hrow
    | some r0 =>
      obtain ⟨m, hm, hloop⟩ := bind_ok_inv hloop
      cases m with
      | Connection => cases ok_inj hloop
      | Listener =>
        exfalso
        have hret_some : ∀ (f : Nat) (lst c : Usize), count.val - c.val ≤ f →
            lst < count →
            Tcp.find_for_loop mem t net sp dp count lst c ≠ ok none := by
          intro f
          induction f with
          | zero =>
            intro lst c hf hlc heq
            unfold Tcp.find_for_loop at heq
            have hge : ¬ (c < count) := fun h => by have : c.val < count.val := h; omega
            simp only [hge, ↓reduceIte, hlc] at heq
            cases ok_inj heq
          | succ f ihf =>
            intro lst c hf hlc heq
            unfold Tcp.find_for_loop at heq
            by_cases hc : c < count
            · simp only [hc, ↓reduceIte] at heq
              obtain ⟨o1, _, heq⟩ := bind_ok_inv heq
              cases o1 with
              | none =>
                obtain ⟨c1, hc1, heq⟩ := bind_ok_inv heq
                have hc1v := add_ok c 1#usize c1 hc1
                exact ihf lst c1 (by simp at hc1v; omega) hlc heq
              | some _ =>
                obtain ⟨m1, _, heq⟩ := bind_ok_inv heq
                cases m1 with
                | Connection => cases ok_inj heq
                | Listener =>
                  obtain ⟨lst1, hlst1, heq⟩ := bind_ok_inv heq
                  obtain ⟨c1, hc1, heq⟩ := bind_ok_inv heq
                  have hc1v := add_ok c 1#usize c1 hc1
                  have hlst1_lt : lst1 < count := by
                    by_cases hle : lst = count
                    · simp only [hle, ↓reduceIte] at hlst1
                      obtain rfl := ok_inj hlst1; exact hc
                    · simp only [hle, ↓reduceIte] at hlst1
                      obtain rfl := ok_inj hlst1; exact hlc
                  exact ihf lst1 c1 (by simp at hc1v; omega) hlst1_lt heq
                | No =>
                  obtain ⟨c1, hc1, heq⟩ := bind_ok_inv heq
                  have hc1v := add_ok c 1#usize c1 hc1
                  exact ihf lst c1 (by simp at hc1v; omega) hlc heq
            · simp only [hc, ↓reduceIte, hlc] at heq
              cases ok_inj heq
        obtain ⟨lst1, hlst1, hloop⟩ := bind_ok_inv hloop
        obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
        have hcur1v := add_ok cur 1#usize cur1 hcur1
        simp at hlst1
        subst hlst1
        exact hret_some fuel cur cur1 (by simp at hcur1v; omega) hlt hloop
      | No =>
        obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
        have hcur1v := add_ok cur 1#usize cur1 hcur1
        by_cases heq : i = cur
        · subst heq
          rw [hrow] at ho
          obtain rfl := Option.some.inj (ok_inj ho)
          exact hm
        · have hne : i.val ≠ cur.val := fun h => heq (UScalar.eq_of_val_eq h)
          exact find_for_loop_none_all_no mem t net sp dp count fuel cur1
            (by simp at hcur1v; omega) hloop i (by simp at hcur1v; omega) hi2 row hrow

private theorem current_at_total_local {Message : Type} :
    ∀ (xs : List (Inc Message)) (last : Inc Message),
      current (xs ++ [last]) (((xs ++ [last]).map fun c => c.own).flatten).length =
        some (last, last.log)
  | [], last => by
    simp [current, Conn.log]
  | c :: rest, last => by
    have hne : (rest ++ [last]) ≠ [] := by simp
    cases h : rest ++ [last] with
    | nil => exact absurd h hne
    | cons d ds =>
      have hlen : ((((c :: rest) ++ [last]).map fun x => x.own).flatten).length =
          c.own.length + (((rest ++ [last]).map fun x => x.own).flatten).length := by
        simp [List.length_append]
      have hnot : ¬ (c.own.length + (((rest ++ [last]).map fun x => x.own).flatten).length < c.own.length) := by
        omega
      rw [hlen, List.cons_append, h, current]
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, ← h]
      exact current_at_total_local rest last

private theorem current_getLast_of_recReads_local {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Msg)} {cs : List (Inc Msg)} {last : Inc Msg}
    (hrec : RecReads cfgOf secret tolPpm cfg log cs)
    (hgl : cs.getLast? = some last) :
    current cs log.length = some (last, last.log) := by
  have hne : cs ≠ [] := fun h => by rw [h] at hgl; cases hgl
  obtain ⟨pre, c, hsplit⟩ := (List.eq_nil_or_concat cs).resolve_left hne
  rw [List.concat_eq_append] at hsplit
  have hce : c = last := by
    rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hgl
    exact Option.some.inj hgl
  rw [hce] at hsplit
  have hlen : log.length = ((cs.map fun x => x.own).flatten).length := by
    have hmap := hrec.2.2.2.2.2.1
    simpa [List.length_map] using congrArg List.length hmap
  rw [hlen, hsplit]
  exact current_at_total_local pre last

theorem find_for_none_no_tcb_no_listen {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends)
    (hfind : Tcp.find_for mem s net sp dp = ok none) :
    endsToPair ends ∉ (held cs (toHostLog l)).tcbs ∧
    ∀ lw ∈ (held cs (toHostLog l)).listening, ¬ lw.takes (endsToPair ends) := by
  unfold Tcp.find_for at hfind
  obtain ⟨n, hcnt, hloop⟩ := bind_ok_inv hfind
  have hall_no : ∀ i row, SlotSome mem s i row → matches_row row ends = ok .No := by
    intro i row ⟨n', hcnt', hi, hrow⟩
    rw [hcnt] at hcnt'; obtain rfl := ok_inj hcnt'
    have hmp := find_for_loop_none_all_no mem s.rows net sp dp n n.val 0#usize
      (by simp) hloop i (Nat.zero_le _) hi row hrow
    rwa [← matches_peer_eq_matches_row row net sp dp ends hends]
  have hcur_owns : ∀ nm, nm ∈ names (toHostLog l) → ∀ c evs,
      current (cs nm) (subLog nm (toHostLog l)).length = some (c, evs) →
      ended (proj (entries evs)) = false →
      evs = c.log ∧ ActiveRowOwns mem laws s l nm c := by
    intro nm hnm c evs hcur hend_f
    have hrec := hR.1 nm hnm
    have hne : cs nm ≠ [] := by
      obtain ⟨c0, r0, heq, -⟩ := hrec.1; rw [heq]; exact List.cons_ne_nil _ _
    obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs nm)).resolve_left hne
    rw [List.concat_eq_append] at hsplit
    have hcur_last := current_getLast_of_recReads_local hrec
      (by rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton])
    rw [hcur] at hcur_last
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcur_last)
    refine ⟨rfl, ?_⟩
    by_contra hno
    have hend_t := (hRows.closed_inc_ended nm hnm c (by rw [hsplit]; simp) hno).1
    change ended c.proto = false at hend_f
    rw [hend_f] at hend_t; cases hend_t
  have hends_eq : ∀ e : conn.Ends,
      endsToPair e =
        { localSocket :=
            { address := match e.network with
                | .V4 s _ => AddressesRoutes.Address.v4 s.bv
                | .V6 s _ => AddressesRoutes.Address.v6 s.bv
              port := UInt16.ofNat e.local_port.val }
          remoteSocket :=
            { address := match e.network with
                | .V4 _ d => AddressesRoutes.Address.v4 d.bv
                | .V6 _ d => AddressesRoutes.Address.v6 d.bv
              port := UInt16.ofNat e.remote_port.val } } := by
    intro e; cases e with | mk n lp rp => cases n <;> rfl
  constructor
  · intro hmem
    simp only [held, List.mem_flatMap] at hmem
    obtain ⟨nm, hnm, hmem_rec⟩ := hmem
    unfold recordAt stateOf at hmem_rec
    cases hcur : current (cs nm) (subLog nm (toHostLog l)).length with
    | none => simp [hcur] at hmem_rec
    | some p =>
      rcases p with ⟨c, evs⟩
      rw [hcur] at hmem_rec
      dsimp only at hmem_rec
      by_cases hend_t : ended (proj (entries evs)) = true
      · simp [hend_t] at hmem_rec
      · have hend_f : ended (proj (entries evs)) = false := Bool.eq_false_iff.mpr hend_t
        obtain ⟨rfl, i, row, hslot, hne_cl, -, hrmi⟩ := hcur_owns nm hnm c evs hcur hend_f
        simp only [hend_f, Bool.false_eq_true, ↓reduceIte] at hmem_rec
        rw [show proj (entries c.log) = c.proto from rfl] at hmem_rec
        cases hph : phase c.agreed c.proto with
        | start =>
          simp only [hph, beq_self_eq_true, ↓reduceIte] at hmem_rec
          cases hli : listens c.log with
          | true =>
            simp only [hli, ↓reduceIte] at hmem_rec
            cases haw_eq : awaitsAt nm (toHostLog l) <;> simp [haw_eq] at hmem_rec
          | false =>
            simp only [hli, Bool.false_eq_true, ↓reduceIte] at hmem_rec
            cases hao : activeOpen c.log with
            | false => simp [hao] at hmem_rec
            | true =>
              simp only [hao, ↓reduceIte, List.mem_singleton] at hmem_rec
              have hne_li : row.state ≠ .Listen := fun hst => by
                have := (hrmi.listen_sync hst).1; rw [hli] at this; cases this
              have hft : HasFourTuple row.state := by
                cases hst : row.state with
                | Closed => exact absurd hst hne_cl
                | Listen => exact absurd hst hne_li
                | _ => trivial
              have hpair : endsToPair row.ends = endsToPair ends :=
                (hrmi.pair_eq hft).trans hmem_rec.symm
              obtain ⟨m, hm, hm_conn, -⟩ := TcpLayerDispatch.matches_row_spec row ends
              rw [hall_no i row hslot] at hm
              obtain rfl := ok_inj hm
              have hbad := hm_conn.mpr ⟨hne_cl, hne_li, by
                rw [hends_eq row.ends, hends_eq ends] at hpair; exact hpair⟩
              cases hbad
        | synSent | synReceived | synchronized =>
          simp [hph] at hmem_rec
          have hft : HasFourTuple row.state := by
            cases hst : row.state with
            | Closed => exact absurd hst hne_cl
            | Listen =>
              have hp := hrmi.phase_eq
              simp [rowPhase, hst, hph] at hp
            | _ => trivial
          have hpair : endsToPair row.ends = endsToPair ends :=
            (hrmi.pair_eq hft).trans hmem_rec.symm
          obtain ⟨m, hm, hm_conn, -⟩ := TcpLayerDispatch.matches_row_spec row ends
          rw [hall_no i row hslot] at hm
          obtain rfl := ok_inj hm
          have hne_li : row.state ≠ .Listen := fun h => by rw [h] at hft; exact hft
          have hbad := hm_conn.mpr ⟨hne_cl, hne_li, by
            rw [hends_eq row.ends, hends_eq ends] at hpair; exact hpair⟩
          cases hbad
  · intro lw hmem htakes
    simp only [held, List.mem_flatMap] at hmem
    obtain ⟨nm, hnm, hmem_rec⟩ := hmem
    unfold recordAt stateOf at hmem_rec
    cases hcur : current (cs nm) (subLog nm (toHostLog l)).length with
    | none => simp [hcur] at hmem_rec
    | some p =>
      rcases p with ⟨c, evs⟩
      rw [hcur] at hmem_rec
      dsimp only at hmem_rec
      by_cases hend_t : ended (proj (entries evs)) = true
      · simp [hend_t] at hmem_rec
      · have hend_f : ended (proj (entries evs)) = false := Bool.eq_false_iff.mpr hend_t
        obtain ⟨rfl, i, row, hslot, hne_cl, hnm_eq, hrmi⟩ := hcur_owns nm hnm c evs hcur hend_f
        simp only [hend_f, Bool.false_eq_true, ↓reduceIte] at hmem_rec
        rw [show proj (entries c.log) = c.proto from rfl] at hmem_rec
        cases hph : phase c.agreed c.proto with
        | synSent | synReceived | synchronized =>
          simp [hph] at hmem_rec
        | start =>
          simp [hph] at hmem_rec
          cases hli : listens c.log with
          | false =>
            simp only [hli, Bool.false_eq_true, ↓reduceIte] at hmem_rec
            split at hmem_rec <;> simp at hmem_rec
          | true =>
            have hst_li : row.state = .Listen := by
              by_contra hne_li
              have hst_ss : row.state = .SynSent := by
                have hp := hrmi.phase_eq
                cases hst : row.state with
                | Closed => exact absurd hst hne_cl
                | Listen => exact absurd hst hne_li
                | SynSent => rfl
                | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                  simp [rowPhase, hst, hph] at hp
              have hft : HasFourTuple row.state := by rw [hst_ss]; trivial
              have hlf := (hrmi.live_sync hft).2 hst_ss
              rw [hli] at hlf; cases hlf
            have haw := (hrmi.listen_sync hst_li).2.2.2.1
            simp only [hli, ↓reduceIte, hnm_eq, haw, List.mem_singleton] at hmem_rec
            subst hmem_rec
            obtain ⟨m, hm, -, hm_li⟩ := TcpLayerDispatch.matches_row_spec row ends
            rw [hall_no i row hslot] at hm
            obtain rfl := ok_inj hm
            have hbad := hm_li.mpr ⟨hst_li, by
              rw [hends_eq ends] at htakes
              cases hbd_r : row.bound <;> simp only [hbd_r, boundToAddr] at htakes ⊢ <;> exact htakes⟩
            cases hbad

#print axioms hostReads_snoc_closed
#print axioms owed_encodes
#print axioms owed_rstFormOk
#print axioms owedItemMatches_of_closed_reply
#print axioms tcp_owe_none_exact
#print axioms tcp_owe_push_exact
#print axioms hostQueueInv_snoc_closed_none
#print axioms hostQueueInv_snoc_closedOwe
#print axioms find_for_none_no_tcb_no_listen

end TcpLayerTopDataArriveClosedPort
