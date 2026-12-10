import TcpLayer.Step.Data.Arrive.Cookie.Queued
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec

/-! # A <SYN> answered with a cookie <SYN,ACK>, at the top relation

The step starts where `take_general` stands once a lookup found no row
(finish plan 2.3 item 2): the host `after` is the clocked host (first
lookup), or the host the tick left once it closed the row the first lookup
found (second lookup). Both no-row exits (`lib.rs` 1469 and 1489) use this
one lemma.

`cookie_queued_step`: with the relation at `after` (at any cookie key), no
row for the pair there, and `cookie_overflow` queuing a cookie <SYN,ACK>
(`some .Cookie`), the relation holds of the host `cookie_overflow` left with
the log extended by `CallsEv.cookieOwe t a reply bytes`. That event reads as
`HostEv.cookie t a (reply, bytes)` (`cookie_evOk`), and its reply goes on the
owed queue as one matching item (`cookieOwed_matches`, `queue_owed_exact`).
The shared stepper is `step_host_reply_owe`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieTag (tcpCookieTag)
open TcpEffect.Cookie (cookieOwed synAckOf advertisedOf peerMssOf)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerStepCookieQueued

variable {M Bf Rn Rw Ow : Type}

private theorem mod_add_ne {cap st k len : Nat} (hst : st < cap) (hk : k < len) (hlen : len < cap) :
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
        TcpSegmentRfc.netOf, Network.version, defaultSendMss, conn.DEFAULT_MSS_V4_eq, hm] <;> rfl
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
        TcpSegmentRfc.netOf, Network.version, defaultSendMss, conn.DEFAULT_MSS_V6_eq, hm] <;> rfl
    | some m =>
      rw [hm] at hmss
      rw [← hmss]
      simp [peerMssOf, core.option.Option.unwrap_or, hm]

/-- A <SYN> answered with a cookie, at the top relation, from the host
`after` on which the lookup found no row for the pair. -/
theorem cookie_queued_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {after s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (net : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (arr : Arriving)
    (hRel : TcpTopRel mem laws config key cookieKey after l h)
    (hclk : after.clock = eff) (hnow : callTime now ≤ eff.val)
    (hover : cookie.Tcp.cookie_overflow mem after net decoded sg eff 0#u32 = ok (some .Cookie, s2))
    -- The arrival read as the spec's `Arriving`.
    (hsrc : arr.seg.header.srcPort = UInt16.ofNat decoded.fields.source_port.val)
    (hdst : arr.seg.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val)
    (hseq : arr.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hfl : arr.seg.header.flags = Flags.ofNat sg.flags.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arr.seg.options)
    (hpair : ∀ ends : conn.Ends,
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
      arr.pair = endsToPair ends ∧
      network arr.pair = some (TcpSegmentRfc.netOf ends.network) ∧
      arr.destination = (match ends.network with
        | .V4 l _ => AddressesRoutes.Address.v4 l.bv
        | .V6 l _ => AddressesRoutes.Address.v6 l.bv) ∧
      arr.source = (match ends.network with
        | .V4 _ r => AddressesRoutes.Address.v4 r.bv
        | .V6 _ r => AddressesRoutes.Address.v6 r.bv))
    (hloc : arr.s.ip.localAddress = arr.destination) (hacc : arr.Accepted)
    (hdisc : discardsIngress arr.arrival = false)
    -- No TCB and no record in LISTEN takes the pair: what the lookup finding
    -- nothing reads as.
    (hno : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs
        (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey after cs l →
      arr.pair ∉ (held cs (toHostLog l)).tcbs ∧
        ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair)
    -- The layer calls of the arrival.
    (hbelow : ∀ t r bs, (CallsEv.cookieOwe t arr r bs : CallsEv Msg).below =
      tookBelow tcpReading h xs)
    (habove : ∀ t r bs, (CallsEv.cookieOwe t arr r bs : CallsEv Msg).above =
      tookAbove tcpReading h xs)
    (hup : ∀ t r bs, List.Forall₂ tcpReading.up (ups xs) (CallsEv.cookieOwe t arr r bs : CallsEv Msg).up)
    (hdown : ∀ t r bs,
      List.Forall₂ tcpReading.down (downs xs) (CallsEv.cookieOwe t arr r bs : CallsEv Msg).down) :
    let form := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ (r : Segment) (bs : Bytes),
      TcpTopRel mem laws config key cookieKey s2 (l ++ [.cookieOwe (form.clock l now) arr r bs])
        (h ++ xs) ∧
      form.At (form.clock l now) [.cookieOwe (form.clock l now) arr r bs] ∧
      OnTime form l [.cookieOwe (form.clock l now) arr r bs] (form.clock l now) (form.clock l now) := by
  intro form
  obtain ⟨codec, at_, ends, route, reply, keyed, slot, hends, hsyn, hdev, hroom_route, hsynAck,
    hqueue⟩ := overflow_cookie hover
  -- The reply the codec made.
  have hrun := (TcpEffect.Cookie.syn_ack_effect codec ends sg.seq (peerMssOf net decoded)
    (advertisedOf route) eff _).mp hsynAck
  obtain ⟨sequence, hadv, hissue, rfl⟩ : ∃ sequence, advertisedOf route ≠ 0#u16 ∧
      cookie.CookieCodec.issue codec ends sg.seq (peerMssOf net decoded) eff = ok (some sequence) ∧
      reply = synAckOf ends sg.seq (advertisedOf route) sequence := by
    cases hrun with
    | reply nonzero issue => exact ⟨_, nonzero, issue, rfl⟩
  set adv := advertisedOf route
  set item := cookieOwed ends (synAckOf ends sg.seq adv sequence) adv
  set r := owedReplySeg item
  set bs := owedReplyBytes item
  obtain ⟨hpair', hnet, hdest, hsrcA⟩ := hpair ends hends
  -- The key the relation carries is the codec's.
  have hsync := hRel.clock_inv.cookie_key_sync
  rw [keyed] at hsync
  obtain ⟨k, rfl, hcodec⟩ : ∃ k, cookieKey = some k ∧ codec = { key := k } := by
    cases cookieKey with
    | none => cases hsync
    | some k => exact ⟨k, rfl, Option.some.inj hsync⟩
  subst hcodec
  -- The time of the event is the clock the call stepped to.
  have hclock_eq : form.clock l now = eff.val := by
    show max (callTime now) (form.latest l) = eff.val
    rw [← hRel.clock_inv.clock_eq, hclk]
    exact Nat.max_eq_right hnow
  -- The ring with room, and the queued item.
  have hcap_ok := hRel.clock_inv.owed_cap_ok
  have hstart := hRel.clock_inv.owed_start_lt
  have hroom : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
    obtain ⟨back', hmut, -⟩ := (owedLaw laws).as_mut after.owed
    cases (TcpEffect.queue_owed_effect mem after item _).mp hqueue with
    | queued asMut room _ _ _ _ =>
      rw [hmut] at asMut
      obtain ⟨hplaces, -⟩ := Prod.mk.inj (Library.ok_inj asMut)
      have := (show after.owed_len.val < (Slice.len _).val from room)
      rw [← hplaces, Slice.len_val] at this
      exact this
  obtain ⟨s2', hq', hshape, hlen, hcap, hent⟩ := queue_owed_exact (laws := laws) after item hcap_ok hstart hroom
  have es2 : s2 = s2' := (Prod.mk.inj (Library.ok_inj (hq'.symm.trans hqueue))).2.symm
  subst es2
  -- The SynAckOk of the reply.
  have hpeer := peerMss_of_rep net _ _ ends hends decoded arr.seg hrep
  obtain ⟨hlocp, hremp⟩ : ends.local_port = decoded.fields.destination_port ∧
      ends.remote_port = decoded.fields.source_port := by
    rw [TcpEffect.ends_of_eq] at hends
    cases net <;> cases Library.ok_inj hends <;> exact ⟨rfl, rfl⟩
  obtain ⟨hadv_le, -⟩ := advertised_default net hdev
  have hok : Cookie.SynAckOk (tcpCookieTag k) (TcpSegmentRfc.netOf ends.network)
      (tcpLocalConfigOf config.receive_bytes key).mmsR (form.clock l now) arr.seg r := by
    rw [hclock_eq]
    exact cookie_synAckOk { key := k } ends sg (peerMssOf net decoded) adv eff sequence arr.seg _
      hsyn hfl hseq (by rw [hsrc, hremp]) (by rw [hdst, hlocp]) hpeer hissue hadv
      (by have h' : adv.val ≤ 1460 := hadv_le
          show adv.val + 20 ≤ 1480; omega)
  have heff : eff.val = max after.clock.val (callTime now) := by
    rw [hclk]; exact (Nat.max_eq_left hnow).symm
  let t := form.clock l now
  let ev : CallsEv Msg := .cookieOwe t arr r bs
  let he : HostEv Msg := .cookie t arr (r, bs)
  refine ⟨r, bs, ?_⟩
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopHandshakeArriveDispatch.step_host_reply_owe (s' := s2) (xs := xs)
    now eff ev he arr r bs item hRel heff rfl (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (fun cs hreads hrows => by
      obtain ⟨hnt, hnl⟩ := hno cs hreads hrows
      exact cookie_evOk hreads hrows net _ _ ends { key := k } hends slot arr t _ r bs hpair' hnet
        hloc hacc hdisc hnt hnl (owedReply_encodes item) hok true)
    (fun _ _ _ hc => by simp [he] at hc)
    (hbelow t r bs) (habove t r bs) (hup t r bs) (hdown t r bs)
    (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
    (by rw [hshape]) (by rw [hshape]) (by rw [hshape]; exact hclk) (by rw [hshape]) hcap hlen hroom
    (fun kk hk => by
      rw [hent _ (Nat.mod_lt _ (by omega)), ite_eq_right (mod_add_ne hstart hk hroom)])
    (by rw [hent _ (Nat.mod_lt _ (by omega)), ite_eq_left rfl])
    (cookieOwed_matches ends sg.seq adv sequence arr hdest hsrcA)
    (by rw [hshape]) (by rw [hshape])
  exact ⟨hRel', hAt, hOT⟩

end TcpLayerStepCookieQueued
