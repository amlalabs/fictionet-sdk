import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.Issue
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Dispatch.FirstKeeper
import TcpLayer.Lemmas.Queue.OwedReply
import TcpLayer.Lemmas.Queue.QueueOwedExact

/-! # A <SYN> answered with a cookie <SYN,ACK> (RFC 4987 §3.6)

A bare <SYN> that no row takes, on a host with a cookie key, for a port a
live connection keeps from its passive OPEN, gets the cookie <SYN,ACK> of
`CookieCodec::syn_ack`, queued on the owed ring with no record
(`Tcp::cookie_overflow`, outcome `queued`); `takeGeneral` answers `Cookie`.
The host form logs it as `CallsEv.cookieOwe t a diffserv reply bytes`, which reads as
`HostEv.cookie t a diffserv (reply, bytes)` and appends the reply to the owed queue.

* `overflow_cookie`: `cookie_overflow` answers `Cookie` only as `queued`.
* `take_general_cookie_queued`: `takeGeneral` then answers `Cookie` with
  the host `queue_owed` left.
* `cookie_item`: the item queued: no Diffserv, TTL or Timestamps of its
  own, the advertised MSS, SYN and ACK, SEG.SEQ+1 acknowledged.
* `cookieOwed_matches`: the item matches its logged reply
  (`owedItemMatches_reply`): the queue grows by one matching item.
* `cookie_synAckOk`: the logged reply is the spec's `Cookie.SynAckOk` for
  the <SYN>, with the form's tag `tcpCookieTag` of the host's key.
* `cookie_evOk`: the host form's rule for the event
  (`HostForm.EvOk (.cookie t a diffserv (reply, bytes))`).

The step at the top relation needs the relation to carry the cookie key
(unit T0); these are the parts below it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieTag (tcpCookieTag)
open TcpEffect.Cookie (cookieOwed synAckOf advertisedOf peerMssOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerStepCookieQueued

variable {M Bf Rn Rw Ow : Type}

/-- `cookie_overflow` answers `Cookie` only for a bare <SYN> for a kept port
on a host with a key, with the cookie <SYN,ACK> queued. -/
theorem overflow_cookie {mem : memory.Memory M Bf Rn Rw Ow} {s s2 : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32}
    (h : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (some .Cookie, s2)) :
    ∃ (codec : cookie.CookieCodec) (at_ : Usize) (row : conn.Conn Bf Rn) (ends : conn.Ends) (route : U64)
      (reply : fictionet_proto_tcp.segment.Outgoing),
      s.cookies = some codec ∧
      Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok (some at_) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpEffect.Cookie.synOnly seg = arrive.SYN ∧
      conn.device_mss network mtu = ok route ∧ ¬ route < 4#u64 ∧
      cookie.CookieCodec.syn_ack codec ends seg.seq (peerMssOf network decoded)
        (advertisedOf route) now = ok (some reply) ∧
      Tcp.queue_owed mem s (cookieOwed ends reply (advertisedOf route) row.settings.listener_tos) = ok (true, s2) := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu _).mp h with
  | queued keyed slot endsOf syn deviceMss room synAck row queue =>
    exact ⟨_, _, _, _, _, _, keyed, slot, row, endsOf, syn, deviceMss, room, synAck, queue⟩

/-- A <SYN> answered with a cookie: `takeGeneral` answers `Cookie`, and the
host is what `cookie_overflow` left. -/
theorem take_general_cookie_queued {mem : memory.Memory M Bf Rn Rw Ow}
    {s s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {now eff : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (overflow : cookie.Tcp.cookie_overflow mem s1 network decoded sg eff mtu =
      ok (some .Cookie, s2)) :
    TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (.Cookie, s2) :=
  TcpLayerTakeGeneral.of_run mem (.kept clock decode seg keep (.cookie find overflow))

/-- The item a cookie <SYN,ACK> is queued as. -/
theorem cookie_item (ends : conn.Ends) (isn : U32) (adv : U16) (sequence : U32) (tos : U8) :
    let o := cookieOwed ends (synAckOf ends isn adv sequence) adv tos
    o.tos = tos ∧ o.hop_limit = none ∧ o.ts_present = false ∧ o.syn_mss = adv ∧
      o.ends = ends ∧ o.seq = sequence ∧ o.ack = core.num.U32.wrapping_add isn 1#u32 ∧
      o.flags = 18#u8 := by
  have hfl := TcpEffect.Cookie.synAckOf_flags ends isn adv sequence
  unfold cookieOwed NO_RESET
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | exact hfl

/-- The queued cookie item matches its logged reply. -/
theorem cookieOwed_matches (ends : conn.Ends) (isn : U32) (adv : U16) (sequence : U32) {tos : U8}
    {diffserv : Nat} (service : tos.val = 4 * diffserv) (arr : Arriving)
    (hdest : arr.destination = match ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv)
    (hsrc : arr.source = match ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv) :
    let o := cookieOwed ends (synAckOf ends isn adv sequence) adv tos
    OwedItemMatches o (.reply arr diffserv (owedReplySeg o) (owedReplyBytes o)) := by
  obtain ⟨same, hhop, -⟩ := cookie_item ends isn adv sequence tos
  exact owedItemMatches_reply _ arr ((congrArg UScalar.val same).trans service) hhop hdest hsrc

/-- The bucket `bucketOf` picks from a table is the spec's `Cookie.bucket`. -/
theorem bucketOf_bucket (network : fictionet_proto_tcp.segment.Network) (mss : U16) (b : U32)
    (h : TcpEffect.Cookie.bucketOf (TcpEffect.Cookie.tableOf network) mss = some b) :
    ∃ hb : b.val < 4,
      Cookie.bucket (TcpSegmentRfc.netOf network).version mss.val = some ⟨b.val, hb⟩ := by
  cases network with
  | V4 l r =>
    unfold TcpEffect.Cookie.bucketOf at h
    simp only [TcpEffect.Cookie.tableOf_v4] at h
    simp only [TcpSegmentRfc.netOf, Network.version, Cookie.bucket, Cookie.mssTable]
    split at h <;> [cases h; skip]
    · rename_i h3; refine ⟨by decide, ?_⟩
      have : 1460 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
      simp [this]
    split at h <;> [cases h; skip]
    · rename_i h3 h2; refine ⟨by decide, ?_⟩
      have a3 : ¬ 1460 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
      have a2 : 1440 ≤ mss.val := by simpa [UScalar.le_equiv] using h2
      simp [a3, a2]
    split at h <;> [cases h; skip]
    · rename_i h3 h2 h1; refine ⟨by decide, ?_⟩
      have a3 : ¬ 1460 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
      have a2 : ¬ 1440 ≤ mss.val := by simpa [UScalar.le_equiv] using h2
      have a1 : 1300 ≤ mss.val := by simpa [UScalar.le_equiv] using h1
      simp [a3, a2, a1]
    split at h <;> [cases h; cases h]
    rename_i h3 h2 h1 h0; refine ⟨by decide, ?_⟩
    have a3 : ¬ 1460 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
    have a2 : ¬ 1440 ≤ mss.val := by simpa [UScalar.le_equiv] using h2
    have a1 : ¬ 1300 ≤ mss.val := by simpa [UScalar.le_equiv] using h1
    have a0 : 536 ≤ mss.val := by simpa [UScalar.le_equiv] using h0
    simp [a3, a2, a1, a0]
  | V6 l r =>
    unfold TcpEffect.Cookie.bucketOf at h
    simp only [TcpEffect.Cookie.tableOf_v6] at h
    simp only [TcpSegmentRfc.netOf, Network.version, Cookie.bucket, Cookie.mssTable]
    split at h <;> [cases h; skip]
    · rename_i h3; refine ⟨by decide, ?_⟩
      have : 8940 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
      simp [this]
    split at h <;> [cases h; skip]
    · rename_i h3 h2; refine ⟨by decide, ?_⟩
      have a3 : ¬ 8940 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
      have a2 : 1440 ≤ mss.val := by simpa [UScalar.le_equiv] using h2
      simp [a3, a2]
    split at h <;> [cases h; skip]
    · rename_i h3 h2 h1; refine ⟨by decide, ?_⟩
      have a3 : ¬ 8940 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
      have a2 : ¬ 1440 ≤ mss.val := by simpa [UScalar.le_equiv] using h2
      have a1 : 1420 ≤ mss.val := by simpa [UScalar.le_equiv] using h1
      simp [a3, a2, a1]
    split at h <;> [cases h; cases h]
    rename_i h3 h2 h1 h0; refine ⟨by decide, ?_⟩
    have a3 : ¬ 8940 ≤ mss.val := by simpa [UScalar.le_equiv] using h3
    have a2 : ¬ 1440 ≤ mss.val := by simpa [UScalar.le_equiv] using h2
    have a1 : ¬ 1420 ≤ mss.val := by simpa [UScalar.le_equiv] using h1
    have a0 : 1220 ≤ mss.val := by simpa [UScalar.le_equiv] using h0
    simp [a3, a2, a1, a0]

/-- The flags of a bare <SYN>: SYN set, ACK, RST and FIN clear. -/
theorem syn_only_flags (fl : U8)
    (h : fl &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN) = arrive.SYN) :
    (Flags.ofNat fl.val).syn = true ∧ (Flags.ofNat fl.val).ack = false ∧
      (Flags.ofNat fl.val).rst = false ∧ (Flags.ofNat fl.val).fin = false := by
  have hv : fl.val &&& 23 = 2 := by
    have := congrArg UScalar.val h
    rw [UScalar.val_and] at this
    simpa [arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq, arrive.FIN_eq] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (·.testBit 1) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 1 <;> decide
  · have := congrArg (·.testBit 4) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 4 <;> decide
  · have := congrArg (·.testBit 2) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 2 <;> decide
  · have := congrArg (·.testBit 0) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 0 <;> decide

/-- The logged reply of a queued cookie is the spec's `Cookie.SynAckOk` for
the <SYN> `syn` at the host's clock `now`, with the tag `tcpCookieTag` of the
host's key: the cookie `issue` made is the spec's token of the pair, the
peer's ISN, the epoch and the bucket of the peer's MSS (`encode_token`). -/
theorem cookie_synAckOk (codec : cookie.CookieCodec) (ends : conn.Ends) (sg : arrive.Seg)
    (peerMss adv : U16) (tos : U8) (now : U64) (sequence : U32) (syn : Segment) (mmsR : Nat)
    (hsyn : TcpEffect.Cookie.synOnly sg = arrive.SYN)
    (hfl : syn.header.flags = Flags.ofNat sg.flags.val)
    (hseq : syn.header.seq = UInt32.ofNat sg.seq.val)
    (hsrc : syn.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : syn.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hpeer : peerMss.val = Cookie.peerMss (TcpSegmentRfc.netOf ends.network) syn)
    (issue : cookie.CookieCodec.issue codec ends sg.seq peerMss now = ok (some sequence))
    (hadv : adv ≠ 0#u16) (hmms : adv.val + 20 ≤ mmsR) :
    let o := cookieOwed ends (synAckOf ends sg.seq adv sequence) adv tos
    Cookie.SynAckOk (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) mmsR now.val syn
      (owedReplySeg o) := by
  intro o
  obtain ⟨-, -, hts, hmss, -, hosq, hoack, hofl⟩ := cookie_item ends sg.seq adv sequence tos
  have hadvv : adv.val ≠ 0 := fun h => hadv (UScalar.eq_of_val_eq h)
  have hadv_lt : adv.val < 65536 := by scalar_tac
  have hloc : UInt16.ofNat ends.local_port.val = UInt16.ofBitVec ends.local_port.bv := by
    apply UInt16.toBitVec_inj.mp
    exact BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 16 ends.local_port.bv.toNat).toNat = ends.local_port.bv.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ends.local_port.bv.isLt)
  have hrem : UInt16.ofNat ends.remote_port.val = UInt16.ofBitVec ends.remote_port.bv := by
    apply UInt16.toBitVec_inj.mp
    exact BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 16 ends.remote_port.bv.toNat).toNat = ends.remote_port.bv.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ends.remote_port.bv.isLt)
  have hisn : UInt32.ofNat sg.seq.val = UInt32.ofBitVec sg.seq.bv := by
    apply UInt32.toBitVec_inj.mp
    exact BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 32 sg.seq.bv.toNat).toNat = sg.seq.bv.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt sg.seq.bv.isLt)
  obtain ⟨fs, fa, fr, ff⟩ := syn_only_flags sg.flags hsyn
  refine {
    bare_syn := ⟨by rw [hfl]; exact fs, by rw [hfl]; exact fa, by rw [hfl]; exact fr,
      by rw [hfl]; exact ff⟩
    seq := ?_
    ack := ?_
    flags := ?_
    ports := ⟨by rw [hdst]; rfl, by rw [hsrc]; rfl⟩
    window := rfl
    options := ⟨UInt16.ofNat adv.val, ?_, ?_, ?_⟩
    no_data := rfl }
  · cases (TcpEffect.Cookie.issue_effect codec ends sg.seq peerMss now _).mp issue with
    | token bucket encode =>
      obtain ⟨hb, hbucket⟩ := bucketOf_bucket ends.network peerMss _ bucket
      refine ⟨⟨_, hb⟩, by rw [← hpeer]; exact hbucket, ?_⟩
      have tk := TcpLayerCookieTag.encode_token codec ends sg.seq _ _ hb encode
      have hep : (TcpEffect.Cookie.epochOf now).val = Cookie.epoch now.val := by
        rw [TcpEffect.Cookie.epochOf_val]; rfl
      show UInt32.ofNat o.seq.val = Cookie.token _ _ (UInt16.ofNat o.ends.local_port.val)
        (UInt16.ofNat o.ends.remote_port.val) syn.header.seq (Cookie.epoch now.val) _
      rw [hosq, show o.ends = ends from rfl, hloc, hrem, hseq, hisn, ← hep]
      apply UInt32.toBitVec_inj.mp
      rw [← tk]
      exact BitVec.eq_of_toNat_eq (by
        show (BitVec.ofNat 32 sequence.bv.toNat).toNat = sequence.bv.toNat
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt sequence.bv.isLt)
  · show UInt32.ofNat o.ack.val = syn.header.seq + 1
    rw [hoack, core.num.U32.wrapping_add_val_eq, UScalar.size_UScalarTyU32, U32.size_eq,
      UInt32.ofNat_mod_size, UInt32.ofNat_add, hseq]
    rfl
  · show Flags.ofNat o.flags.val = Cookie.synAckOnly
    rw [hofl]; rfl
  · rw [UInt16.toNat_ofNat_of_lt' (by simp only [UInt16.size]; omega)]; omega
  · rw [UInt16.toNat_ofNat_of_lt' (by simp only [UInt16.size]; omega)]; exact hmms
  · show owedOptions o = _
    rw [owedOptions_cookie hts (by rw [hmss]; exact hadv), hmss]

/-- The host form's rule for a <SYN> answered with a cookie (`HostForm.EvOk
(.cookie t a diffserv (reply, bytes))`): the segment arrived for this host's address
and decodes, is not discarded at ingress, no TCB and no record in LISTEN
takes its pair (`hnt`, `hnl`, what `find_for` answering none reads as), a
live connection's passive OPEN keeps its port (`persistent_slot_kept`), the
reply encodes, it is the `Cookie.SynAckOk` of the form's tag at `t`, and its Diffserv field is
that of the first listener that keeps the port (`service`, `firstKeeper_diffserv`). -/
theorem cookie_evOk {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (codec : cookie.CookieCodec) {at_ : Usize}
    (hends : ends_of net sp dp = ok ends)
    (hslot : Tcp.persistent_listener_slot mem s net dp = ok (some at_))
    (arr : Arriving) (t mmsR unset diffserv : Nat) (reply : Segment) (bytes : Bytes)
    (hpair : arr.pair = endsToPair ends)
    (hnet : network arr.pair = some (TcpSegmentRfc.netOf ends.network))
    (hloc : arr.s.ip.localAddress = arr.destination) (hacc : arr.Accepted)
    (hdisc : discardsIngress arr.arrival = false)
    (hnt : arr.pair ∉ (held cs (toHostLog l)).tcbs)
    (hnl : ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair)
    (henc : Encodes (TcpSegmentRfc.netOf ends.network) reply bytes)
    (hok : Cookie.SynAckOk (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) mmsR t
      arr.seg reply)
    (service : (firstKeeper cs (toHostLog l) arr.pair).map (listenerDiffservAt unset cs (toHostLog l)) =
      some diffserv)
    (dropSynFin : Bool) :
    EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l)
      (.cookie t arr diffserv (reply, bytes)) dropSynFin (some ⟨tcpCookieTag codec.key, mmsR, unset⟩) := by
  have kept : ∃ k ∈ kept cs (toHostLog l), k.takes arr.pair := by
    rcases TcpLayerDispatch.persistent_slot_kept hR hRows net sp dp ends hends hslot with
      k | ⟨lw, mem_lw, takes⟩
    · rw [hpair]; exact k
    · exact absurd (hpair ▸ takes) (hnl lw mem_lw)
  exact ⟨hloc, hacc, ⟨_, hnet, henc⟩, hdisc, hnt, hnl, kept, ⟨tcpCookieTag codec.key, mmsR, unset⟩,
    TcpSegmentRfc.netOf ends.network, rfl, hnet, hok, service⟩

/-- The peer's MSS the cookie reads (`peerMssOf`: the first MSS option the
decoder kept, else the RFC 9293 default) is the spec's `Cookie.peerMss` of
the segment (its first MSS option, else the default). -/
theorem peerMss_of_rep (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : Segment)
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options) :
    (peerMssOf net decoded).val = Cookie.peerMss (TcpSegmentRfc.netOf ends.network) seg := by
  have hmss := hrep.mss
  have hvals : seg.mssValues = seg.options.filterMap TcpSegmentRfc.mssOf := by
    unfold Segment.mssValues
    congr 1
  unfold Cookie.peerMss
  rw [hvals, List.headD_eq_head?_getD]
  rw [TcpEffect.ends_of_eq] at hends
  cases net with
  | V4 a b =>
    cases Library.ok_inj hends
    cases hm : decoded.options.mss with
    | none =>
      rw [hm] at hmss
      simp only [Option.map_none] at hmss
      rw [← hmss]
      simp [peerMssOf, TcpEffect.Cookie.defaultPeerMss, core.option.Option.unwrap_or,
        TcpSegmentRfc.netOf, Network.version, defaultSendMss, conn.DEFAULT_MSS_V4_eq, hm]
    | some m =>
      rw [hm] at hmss
      rw [← hmss]
      simp [peerMssOf, core.option.Option.unwrap_or, hm]
  | V6 a b =>
    cases Library.ok_inj hends
    cases hm : decoded.options.mss with
    | none =>
      rw [hm] at hmss
      simp only [Option.map_none] at hmss
      rw [← hmss]
      simp [peerMssOf, TcpEffect.Cookie.defaultPeerMss, core.option.Option.unwrap_or,
        TcpSegmentRfc.netOf, Network.version, defaultSendMss, conn.DEFAULT_MSS_V6_eq, hm]
    | some m =>
      rw [hm] at hmss
      rw [← hmss]
      simp [peerMssOf, core.option.Option.unwrap_or, hm]

end TcpLayerStepCookieQueued

namespace TcpLayerStepCookieQueued

variable {M Bf Rn Rw Ow : Type}

/-- The second no-row exit (`lib.rs` 1489): the tick closed the row the
first lookup found, the second lookup found nothing on the host `after` the
tick left, and `cookie_overflow` queued a cookie there: `takeGeneral`
answers `Cookie` with the host `cookie_overflow` left. -/
theorem take_general_cookie_queued_gone {mem : memory.Memory M Bf Rn Rw Ow}
    {s s1 after s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {now eff : U64} {mtu : U32} {at_ : Usize}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, after))
    (findAgain : Tcp.find_for mem after network decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (overflow : cookie.Tcp.cookie_overflow mem after network decoded sg eff mtu =
      ok (some .Cookie, s2)) :
    TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (.Cookie, s2) :=
  TcpLayerTakeGeneral.of_run mem
    (.kept clock decode seg keep (.goneCookie find tick findAgain overflow))

/-- `takeGeneral` answers `Cookie` only at one of the two no-row exits: on
the host `after` that the lookup found nothing on (the clocked host itself,
or the host the tick left once it closed the row the first lookup found),
`cookie_overflow` queued a cookie and left the host `takeGeneral` answers. -/
theorem take_general_cookie_inv {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {now : U64} {mtu : U32}
    (h : TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (.Cookie, s')) :
    ∃ (eff : U64) (s1 after : Tcp M Bf Rn Rw Ow) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, s1) ∧
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      syn_ignored sg.flags syns network = ok false ∧
      (after = s1 ∨ ∃ at_, Tcp.find_for mem s1 network decoded.fields.source_port
          decoded.fields.destination_port = ok (some at_) ∧
        Tcp.tick_row_for_take mem s1 at_ eff = ok (true, after)) ∧
      Tcp.find_for mem after network decoded.fields.source_port
        decoded.fields.destination_port = ok none ∧
      cookie.Tcp.cookie_overflow mem after network decoded sg eff mtu = ok (some .Cookie, s') := by
  have run := (TcpLayerTakeGeneral.take_general_effect mem s network bytes syns traffic now mtu _ _).mp h
  cases run with
  | kept clock decode seg keep found =>
    cases found with
    | cookie find overflow => exact ⟨_, _, _, _, _, clock, decode, seg, keep, .inl rfl, find, overflow⟩
    | goneCookie find tick findAgain overflow =>
      exact ⟨_, _, _, _, _, clock, decode, seg, keep, .inr ⟨_, find, tick⟩, findAgain, overflow⟩
    | row _ _ _ atRow => cases atRow
    | moved _ _ _ _ atRow => cases atRow

end TcpLayerStepCookieQueued
