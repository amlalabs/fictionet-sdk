import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Base.Quoted
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Echo.V4Echo
import IpLayer.Lemmas.V4.Deliver.V4DeliverPost
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.Recv4
import IpLayer.Lemmas.SpecFields.Pmtu4

/-! # IP layer proofs: V4 Deliver

This file: `answer4_of_error_kind`, `v4_deliver_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- Helper for `Answer4` on an accepted ICMPv4 message with `kind ∈ {3, 11, 12}`
(unconditional, handling `Icmp4HasError .shortQuote`, `quotedProtocol = none`,
and `quotedProtocol = some pr` including `pr = 1`). -/
theorem answer4_of_error_kind
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (st : HostPaths) (w : List UInt8) (link : StackBoundary.LinkCast)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (spec_c : Option (List UInt8)) (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst)
    (h8 : 8 ≤ (payload4 w).length)
    (htk : byteAt (payload4 w) 0 = 3 ∨ byteAt (payload4 w) 0 = 11 ∨ byteAt (payload4 w) 0 = 12) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st w link act [] st := by
  by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link
  · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
    · let q0 := (payload4 w).drop 8
      cases hqp : deliveredQuotedProtocol4 q0 with
      | none =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmn,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                outcome := ⟨rfl, rfl⟩ },
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmn,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                outcome := ⟨rfl, rfl⟩ },
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmn,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                outcome := ⟨rfl, rfl⟩ },
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | some pr =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.destinationUnreachable (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmn,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                  outcome := ⟨rfl, ?_⟩ },
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          split_ifs <;> simp [TooBigReceived4, hostOf, RfcFormIpReading.ipHostOf]
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.timeExceeded (BitVec.ofNat 8 (icmpCode (payload4 w))) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmn,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                  outcome := ⟨rfl, rfl⟩ },
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.parameterProblem (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmn,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                  outcome := ⟨rfl, rfl⟩ },
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
  · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

/-- What answering an Echo Request from a host `hx` owing nothing gives, by name: the rest of
`v4.deliver` runs (`ran`), the answer `act` with the frames `owe` it owes, and the host `h'`
after it. -/
private structure EchoAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (qx : Whole.State)
    (hx h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (ran : Prop) : Prop where
  run : ran
  answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t qx.paths (wire p.val) (castOf link) act owe qx.paths
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { qx with owed := qx.owed ++ owe }
  now_eq : h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  limit_last : h'.limit.last = hx.limit.last

/-- What answering a Redirect from a host `hx` owing nothing gives, with its witnesses, by
name: the rest of `v4.deliver` runs (`ran`), the answer `act`, the paths and owed frames after
it, and the host `h'`. -/
private structure RedirectAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (qx : Whole.State)
    (hx h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (ran : Prop) : Type where
  act : Icmp4Action
  paths : HostPaths
  owed : List StackBoundary.Frame
  run : ran
  answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t qx.paths (wire p.val) (castOf link) act [] paths
  rerouted : Rerouted (hostOf c e4 e6 g4 g6) paths qx.owed owed
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { qx with paths := paths, owed := owed }
  now_eq : h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  limit_last : h'.limit.last = hx.limit.last

/-- Unconditional IPv4 whole-datagram delivery (`v4.deliver`): non-ICMP transport
datagrams and ICMP errors ALWAYS refine `Whole.Step.recv4`/`Whole.Step.icmp4`
(never bailing out on `icmp.len > 0`). Echo Request and Redirect first settle
the owed queue when it is not empty (`Host.settle_owed`: the outgrown head
messages are dropped, `ds`, each an `outTooBig` at `t`); only they can then
hit the bail-out disjunct, when a message that fits is still owed (both have
`v4Protocol = 1`, matching Form 2 `controlOnly`). -/
theorem v4_deliver_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hot : v4.taken p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (hwh : Whole4 (wire p.val))
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (httl : h.ttl.val = v4Ttl (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not)
    (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (hmc : cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h) :
    ∃ a h', V4DeliverPost mem c e4 e6 g4 g6 s q now t link p h cast a h' := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  by_cases hp1 : h.protocol = 1#u8
  · -- ICMPv4 path (`v4.icmp`)!
    have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
    obtain ⟨eff, host1, htickPost⟩ := host_tick_val mem s.host now
    have htick := htickPost.run; have heff_val := htickPost.eff_val
    have hhost1_eq := htickPost.host_eq
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_left _ _
    have hnow1_max : host1.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rw [hhost1_eq, heff_val]; omega
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q := by
      rw [hhost1_eq]; exact ipInv_with_now hinv eff heff_ge (by have := hinv.limitNow.2; omega)
    have hr4z : host1.routes4_len = 0#usize := by rw [hhost1_eq]; exact hinv.defaults.2.1
    have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
    have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.fields.total_le_len
    obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := h.header_len, «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice h.header_len.val h.total_len.val ∧
          sl.length = h.total_len.val - h.header_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hmsg_w : wire msg.val = payload4 (wire p.val) := by
      rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
      simp only [List.slice, wire_take, wire_drop]
    have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by
      rw [← hmsg_w, wire_length]
    obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
    have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by
      rw [← hmsg_w]; exact hcsum_iff
    have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
        x = ok a → f a = r → (do let y ← x; f y) = r := by
      intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
    have htick_done :
        (do
          let (now1, host1') ← Host.tick mem s.host now
          if host1'.routes4_len != 0#usize then do
            let host2 ← Host.set_now mem host1' now1
            ok (fictionet_core.layer.Arrival.Done, host2)
          else ok (fictionet_core.layer.Arrival.Done, host1')) =
        (ok (fictionet_core.layer.Arrival.Done, host1) :
          Result (fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb)) := by
      rw [htick, bind_ok]
      change (if host1.routes4_len != 0#usize then _ else _) = _
      rw [hr4z]; rfl
    have htick_bind : ∀ {β : Type} (f : Host M A4 A6 R4 R6 Sl Re Ms Mb → Result β),
        (do
          let (now1, host1') ← Host.tick mem s.host now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f host1 := by
      intro β f
      rw [htick, bind_ok]
      change ((if host1.routes4_len != 0#usize then Host.set_now mem host1 eff else ok host1) >>= f) = f host1
      rw [hr4z]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    -- The same tick from any host with no IPv4 routes (a settled one).
    have htick_bindx : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (effx : U64) {β : Type}
        (f : Host M A4 A6 R4 R6 Sl Re Ms Mb → Result β),
        Host.tick mem hx now = ok (effx, { hx with now := effx }) → hx.routes4_len = 0#usize →
        (do
          let (now1, host1') ← Host.tick mem hx now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f { hx with now := effx } := by
      intro hx effx β f ht hr
      rw [ht, bind_ok]
      change ((if hx.routes4_len != 0#usize then Host.set_now mem { hx with now := effx } effx
        else ok { hx with now := effx }) >>= f) = _
      rw [hr]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    have bind_congr : ∀ {α β : Type} (x : Result α) (f g : α → Result β),
        (∀ a, f a = g a) → (do let y ← x; f y) = (do let y ← x; g y) :=
      fun _ _ _ h => by rw [funext h]; rfl
    -- What an Echo Request and a Redirect do once nothing (or nothing that
    -- fits) is owed: tick, then answer or update the cache.
    let echoK : Host M A4 A6 R4 R6 Sl Re Ms Mb →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb) := fun hx => do
      let (now1, host2) ← Host.tick mem hx now
      let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
      let i2 ← Slice.index_usize msg 4#usize
      let i3 ← Slice.index_usize msg 5#usize
      let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
      let i5 ← Slice.index_usize msg 6#usize
      let i6 ← Slice.index_usize msg 7#usize
      let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
      let host4 ← v4.echo mem host3 h { identifier := i4, sequence := i7 } p
      ok (fictionet_core.layer.Arrival.Done, host4)
    let redirK : Host M A4 A6 R4 R6 Sl Re Ms Mb →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb) := fun hx => do
      let (now1, host2) ← Host.tick mem hx now
      let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
      let host4 ← v4.handle_redirect mem host3 h.source msg
      ok (fictionet_core.layer.Arrival.Done, host4)
    have hdeliv_prefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
        (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok (fictionet_core.layer.Arrival.Done, host1)
         else do
           let kind ← Slice.index_usize msg 0#usize
           let code ← Slice.index_usize msg 1#usize
           if kind = 8#u8 then do
             let b ← match cast with
               | .Ours => ok true
               | .Broadcast => ok false
               | .Multicast => ok false
               | .Not => ok false
               | .Acquiring => ok false
             if (code = 0#u8) && b then
               if s.host.icmp.len > 0#usize then do
                 let hs ← Host.settle_owed mem s.host now
                 if hs.icmp.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, hs)
                 else echoK hs
               else echoK s.host
             else ok (fictionet_core.layer.Arrival.Done, host1)
           else if kind = 5#u8 then
             if s.host.icmp.len > 0#usize then do
               let hs ← Host.settle_owed mem s.host now
               if hs.icmp.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, hs)
               else redirK hs
             else redirK s.host
           else
             if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok (fictionet_core.layer.Arrival.Done, host1)
             else do
               let (host2, arrived) ←
                 if kind = 3#u8 then
                   if code = 4#u8 then do
                     let (c4, local4) ← match cast with
                       | .Ours => ok (v4.Cast4.Ours, true)
                       | .Broadcast => ok (v4.Cast4.Broadcast, false)
                       | .Multicast => ok (v4.Cast4.Multicast, false)
                       | .Not => ok (v4.Cast4.Not, false)
                       | .Acquiring => ok (v4.Cast4.Acquiring, false)
                     let h2 ← if local4 then v4.fragmentation_needed mem host1 h.destination msg else ok host1
                     ok (h2, ({ cast := c4, link := link } : v4.Arrived))
                   else ok (host1, ({ cast := cast, link := link } : v4.Arrived))
                 else ok (host1, ({ cast := cast, link := link } : v4.Arrived))
               let o1 ← v4.quoted mem host2 h arrived p
               match o1 with
               | none => ok (fictionet_core.layer.Arrival.Done, host2)
               | some e => ok (fictionet_core.layer.Arrival.Up e, host2)) := by
      unfold v4.deliver v4.icmp
      simp only [hicmp_n, hp1, ↓reduceIte, hot, bind_ok, hmsg_op, hcsum_op]
      by_cases hbad0 : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · simp only [hbad0, ↓reduceIte]; exact htick_done
      · simp only [hbad0, Bool.false_eq_true, ↓reduceIte]
        refine bind_congr _ _ _ fun kind => ?_
        refine bind_congr _ _ _ fun code => ?_
        by_cases hk80 : kind = 8#u8
        · simp only [hk80, ↓reduceIte]
          refine bind_congr _ _ _ fun b => ?_
          by_cases hcb0 : ((code = 0#u8) && b) = true
          · simp only [hcb0, ↓reduceIte]; rfl
          · simp only [hcb0, Bool.false_eq_true, ↓reduceIte]; exact htick_done
        · simp only [hk80, ↓reduceIte]
          by_cases hk50 : kind = 5#u8
          · simp only [hk50, ↓reduceIte]; rfl
          · simp only [hk50, ↓reduceIte]; exact htick_bind _
    by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · -- Short message or bad checksum → `¬ IcmpAccepted4`!
      have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
        intro hia
        obtain ⟨hcv, h8, _⟩ := hia.2.2 none
        unfold control4 at hcv h8; rw [hmsg_wlen] at h8
        have hlt8_f : ¬ (Slice.len msg < 8#usize) := by
          change ¬ (msg.length < 8); omega
        have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
        simp [hlt8_f, hcs0] at hbad
      have hnolearn : q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) = q.pmtu4 := by
        unfold Pmtu4Cache.observeIcmp
        dsimp only
        split
        · rename_i learn
          have hlearn := Pmtu4Learns.of_cond learn
          have valid : ChecksumVerifies (payload4 (wire p.val)) := hlearn.checksum_ok
          have hquote := hlearn.quoted_protocol
          have long : 20 ≤ ((payload4 (wire p.val)).drop 8).length := by
            by_contra short
            simp [quotedProtocol4, short] at hquote
            exact short (by simpa only [List.length_drop] using hquote.1)
          rw [List.length_drop, hmsg_wlen] at long
          have notShort : ¬ (Slice.len msg < 8#usize) := by
            change ¬ msg.length < 8
            omega
          have csumOk : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr valid)
          simp [notShort, csumOk] at hbad
        · rfl
      refine ⟨.Done, host1, {
        run := by rw [hdeliv_prefix, hbad]; simp only [↓reduceIte],
        not_refused := trivial,
        settle := ⟨[], q, {
          runs := .nil rfl,
          q0_eq := rfl,
          now_ticked := (fun h => absurd rfl h),
          host := ⟨s.host, {
              inv := hinv, limit_last := rfl,
              none_dropped := (fun _ => rfl),
              now_eq := (fun h => absurd rfl h) }⟩,
          outcome := Or.inl ?_ }⟩ }⟩
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q, {
          step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
            icmp_protocol := hp1v, accepted := hacc, recv_icmp := fun h => hnia h.1,
            answer := ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩, rerouted := rerouted_refl _ _ _,
            state_eq := by rw [hnolearn]; cases q; simp },
          below := rfl,
          above := rfl,
          up := rfl,
          down := rfl,
          time := Or.inr ⟨rfl, hnow1_max⟩,
          inv := hinv1,
          limit_last := by rw [hhost1_eq],
          sent4 := rfl,
          errors6 := rfl }⟩
    · -- Valid length ≥ 8 and valid checksum!
      have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false :=
        Bool.eq_false_iff.mpr hbad
      have hbad_f := hbad_f'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
      have h8m : 8 ≤ msg.length := by
        have : ¬ (msg.length < 8) := hbad_f.1; omega
      have h8 : 8 ≤ (payload4 (wire p.val)).length := by omega
      have hcv : ChecksumVerifies (payload4 (wire p.val)) :=
        hcsum_cv.mp (by rw [hbad_f.2]; rfl)
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      have hbt1 : byteAt (payload4 (wire p.val)) 1 = code.val := by
        rw [← hmsg_w, hcode_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
      obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
      obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
        specDest_choice c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 (castOf link) haddr d_m hdm
      have hlim1_eq : host1.limit.last = s.host.limit.last := by rw [hhost1_eq]
      by_cases hk8 : kind = 8#u8
      · have ht8 : byteAt (payload4 (wire p.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
        have hnolearn (cache : Pmtu4Cache) := pmtu4_no_observe_of_type cache
          (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) (by change byteAt (payload4 (wire p.val)) 0 ≠ 3; omega)
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
          refine RecvIcmp4QuotedFields.none_of fun hq => ?_
          have heq4 := hq.error_quote
          rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
        by_cases hcond8 : (code = 0#u8) ∧ cast = .Ours
        · obtain ⟨hc0_u, hcast_ours⟩ := hcond8
          have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
          obtain ⟨_, hloc_d, hnl_b⟩ := hours.mp hcast_ours
          have hnl_c : castOf link ≠ .broadcast := by cases link <;> simp [castOf] at hnl_b ⊢
          obtain ⟨i2, hi2, hi2v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
          obtain ⟨i3, hi3, hi3v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
          obtain ⟨i5, hi5, hi5v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
          obtain ⟨i6, hi6, hi6v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
          let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
          let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])
          have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4) := by
            apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
            have hval : idU.val = i2.val * 256 + i3.val := by
              dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
              simp [Wire.beNat]
            have hbe : be16 (payload4 (wire p.val)) 4 = i2.val * 256 + i3.val := by
              rw [← hmsg_w]; unfold be16 beNat byteAt wire
              simp [List.range_succ, hi2v, hi3v,
                List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
                List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
            rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i2; have := u8_lt i3; omega)]
          have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6) := by
            apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
            have hval : sqU.val = i5.val * 256 + i6.val := by
              dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
              simp [Wire.beNat]
            have hbe : be16 (payload4 (wire p.val)) 6 = i5.val * 256 + i6.val := by
              rw [← hmsg_w]; unfold be16 beNat byteAt wire
              simp [List.range_succ, hi5v, hi6v,
                List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
                List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
            rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i5; have := u8_lt i6; omega)]
          have hmean_echo : icmp4Meaning (payload4 (wire p.val)) =
              some (.echo 0 idU.bv sqU.bv ((payload4 (wire p.val)).drop 8)) := by
            unfold icmp4Meaning icmp4MinLength icmpType icmpCode
            rw [ht8, hc0, ← hid_eq, ← hsq_eq]
            simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
          -- From a host owing nothing (`s.host` itself, or the settled one).
          have hecho_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (qx : Whole.State),
              IpInv mem c e4 e6 g4 g6 { s with host := hx } qx → hx.icmp.len.val = 0 →
              hx.icmp.count = s.host.icmp.count →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
              ∃ h' act owe, EchoAnswered mem c e4 e6 g4 g6 s now t link p qx hx h' act owe
                (echoK hx = ok (.Done, h')) := by
            intro hx qx hinvx hlenx hcntx hge hle
            obtain ⟨effx, hx1, htickPost⟩ := host_tick_val mem hx now
            have htickx := htickPost.run; have heffx := htickPost.eff_val
            have hhx1 := htickPost.host_eq
            subst hhx1
            have heffx' : effx.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [heffx]; omega
            have hinvx1 : IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx :=
              ipInv_with_now hinvx effx (by rw [heffx]; exact Nat.le_max_left _ _)
                (by have : hx.now.val < U64.max := hinvx.limitNow.2; omega)
            obtain ⟨h', hecho_post⟩ :=
              v4_echo_spec mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx hinvx1
                (by show 0 < hx.icmp.count.val; rw [hcntx]; exact hcnt_pos) h { identifier := idU, sequence := sqU } p
                (wire p.val) rfl hwf hwh hclean hp1v (castOf link) hnl_c haddr hloc_d
                hhl htl hsrc hdst d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
            have hecho := hecho_post.run
            have hlim' := hecho_post.limit_last
            have hnow' := hecho_post.now_kept
            have hres := hecho_post.outcome
            rcases hres with ⟨hpos, _⟩ | ⟨act, owe, hans, hinv'⟩
            · exfalso
              have h1 : hx.icmp.len.val = hx.icmp.count.val := hpos
              have h2 : hx.icmp.count = s.host.icmp.count := hcntx
              rw [h2] at h1; omega
            · refine ⟨h', act, owe, {
                run := ?_, answer := hans, inv := hinv',
                now_eq := by rw [hnow']; exact heffx', limit_last := hlim' }⟩
              refine (htick_bindx hx effx _ htickx hinvx.defaults.2.1).trans ?_
              simp only [bind_ok, hi2, hi3, hi5, hi6, lift, idU, sqU, hecho]
          by_cases hicmp_pos : s.host.icmp.len > 0#usize
          · obtain ⟨settled⟩ :=
              IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
            have hsettle := settled.run; have hft := settled.fitted
            have hnnil := settled.none_dropped; have hncons := settled.now_eq
            have hinv0 := settled.inv
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if settled.ring.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := settled.ring, now := settled.clock })
                 else echoK { s.host with icmp := settled.ring, now := settled.clock }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hc0_u, decide_true, Bool.true_and, hicmp_pos, hsettle]
            have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]; exact Nat.le_max_right _ _
              · rw [hncons hd]
            have hq0 := hft.stateEq
            by_cases hpos1 : settled.ring.len > 0#usize
            · refine ⟨.Done, { s.host with icmp := settled.ring, now := settled.clock }, {
                run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte],
                not_refused := trivial,
                settle := ⟨settled.drops, settled.state, {
                  runs := hft.runs,
                  q0_eq := hq0,
                  now_ticked := hncons,
                  host := ⟨{ s.host with icmp := settled.ring, now := settled.clock }, {
                      inv := hinv0, limit_last := rfl,
                      none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                      now_eq := hncons }⟩,
                  outcome := Or.inr {
                      arrival_done := rfl, limit_last := rfl, icmp_protocol := hp1v, owed_left := ?_,
                      inv := hinv0, none_dropped := fun hd => by rw [hft.same hd, hnnil hd] } }⟩ }⟩
              rw [← hft.rest]; intro hnil
              have h1 := hinv0.owed.frames_len
              rw [hnil] at h1
              have h2 : 0 < settled.ring.len.val := hpos1
              simp only [List.length_nil] at h1; omega
            · have hlen0 : settled.ring.len.val = 0 := by
                have : ¬ (0 < settled.ring.len.val) := hpos1
                omega
              obtain ⟨h', act, owe, hE⟩ :=
                hecho_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 hlen0 hft.count hn_ge hn_le
              have hk := hE.run; have hans := hE.answer; have hinv' := hE.inv
              have hnow' := hE.now_eq; have hlim' := hE.limit_last
              refine ⟨.Done, h', {
                run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk,
                not_refused := trivial,
                settle := ⟨settled.drops, settled.state, {
                  runs := hft.runs,
                  q0_eq := hq0,
                  now_ticked := fun _ => hnow',
                  host := ⟨{ s.host with icmp := settled.ring, now := settled.clock }, {
                      inv := hinv0, limit_last := rfl,
                      none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                      now_eq := hncons }⟩,
                  outcome := Or.inl ?_ }⟩ }⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { settled.state with owed := settled.state.owed ++ owe }, {
                  step := StepIcmp4Facts.step (paths := settled.state.paths) (owed' := settled.state.owed) {
                    icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                    answer := hans, rerouted := rerouted_refl _ _ _,
                    state_eq := by rw [hnolearn] },
                  below := rfl,
                  above := rfl,
                  up := rfl,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow'⟩,
                  inv := hinv',
                  limit_last := hlim',
                  sent4 := by rw [hq0],
                  errors6 := by rw [hq0] }⟩
          · have hicmp0 : s.host.icmp.len.val = 0 := by scalar_tac
            obtain ⟨h', act, owe, hE⟩ :=
              hecho_from s.host q hinv hicmp0 rfl (le_refl _) (Nat.le_max_right _ _)
            have hk := hE.run; have hans := hE.answer; have hinv' := hE.inv
            have hnow' := hE.now_eq; have hlim' := hE.limit_last
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hc0_u, decide_true, Bool.true_and, hicmp_pos]
              exact hk
            refine ⟨.Done, h', {
              run := hdeliv_ok,
              not_refused := trivial,
              settle := ⟨[], q, {
                runs := .nil rfl,
                q0_eq := rfl,
                now_ticked := (fun h => absurd rfl h),
                host := ⟨s.host, {
                    inv := hinv, limit_last := rfl,
                    none_dropped := (fun _ => rfl),
                    now_eq := (fun h => absurd rfl h) }⟩,
                outcome := Or.inl ?_ }⟩ }⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { q with owed := q.owed ++ owe }, {
                step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                  icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                  answer := hans, rerouted := rerouted_refl _ _ _,
                  state_eq := by rw [hnolearn] },
                below := rfl,
                above := rfl,
                up := rfl,
                down := rfl,
                time := Or.inr ⟨rfl, hnow'⟩,
                inv := hinv',
                limit_last := hlim',
                sent4 := rfl,
                errors6 := rfl }⟩
        · -- `kind = 8` but `code ≠ 0` or `cast ≠ .Ours` → discard!
          have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok]
            cases hcc : cast with
            | Not => exact absurd hcc hcast_ne
            | Acquiring => exact absurd hcc hcast_acq
            | Broadcast | Multicast => simp [hk8]
            | Ours =>
              have hcne : code ≠ 0#u8 := fun e => hcond8 ⟨e, hcc⟩
              simp [hk8, hcne]
          have hans : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) .discard [] q.paths := by
            refine ⟨fun hia => ⟨d_m, hdm, fun hnoerr => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
            by_cases hc0_u : code = 0#u8
            · have hcast_no : cast ≠ .Ours := fun e => hcond8 ⟨hc0_u, e⟩
              have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
              have hme : icmp4Meaning d_m.payload = some (.echo 0
                  (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4))
                  (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6))
                  ((payload4 (wire p.val)).drop 8)) := by
                rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                rw [ht8, hc0]; simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
              have hdm_dst : d_m.header.dst = h.destination.bv := by
                unfold ipv4Meaning at hdm; dsimp only at hdm
                split at hdm
                · split at hdm
                  · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)])
                  · cases hdm
                · cases hdm
              refine Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hme,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hme, Or.inr ⟨rfl, Or.inl ?_⟩⟩,
                  outcome := ⟨rfl, rfl⟩ }
              rw [hdm_dst]
              cases hcc : cast with
              | Not => exact absurd hcc hcast_ne
              | Acquiring => exact absurd hcc hcast_acq
              | Ours => exact absurd hcc hcast_no
              | Broadcast =>
                obtain ⟨_, hbi, _⟩ := hbc.mp hcc
                rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
                · left; unfold v4IsLimitedBroadcast; simpa using h1
                · right; left; unfold v4IsZeroBroadcast; simpa using h2
                · right; right; left
                  show (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                  rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
              | Multicast =>
                have hmc_d := (hmc.mp hcc).class_d
                right; right; right; unfold v4IsMulticast
                simp only [UScalar.bv_toNat, hmc_d]
            · exfalso
              apply hnoerr .undefinedCode
              rw [hdm_pay]; unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes
              rw [ht8, hbt1]
              refine ⟨by omega, by decide, fun e => hc0_u (UScalar.eq_of_val_eq e)⟩
          refine ⟨.Done, host1, {
            run := hdeliv_ok,
            not_refused := trivial,
            settle := ⟨[], q, {
              runs := .nil rfl,
              q0_eq := rfl,
              now_ticked := (fun h => absurd rfl h),
              host := ⟨s.host, {
                  inv := hinv, limit_last := rfl,
                  none_dropped := (fun _ => rfl),
                  now_eq := (fun h => absurd rfl h) }⟩,
              outcome := Or.inl ?_ }⟩ }⟩
          refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q, {
              step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                answer := hans, rerouted := rerouted_refl _ _ _,
                state_eq := by rw [hnolearn]; cases q; simp },
              below := rfl,
              above := rfl,
              up := rfl,
              down := rfl,
              time := Or.inr ⟨rfl, hnow1_max⟩,
              inv := hinv1,
              limit_last := hlim1_eq,
              sent4 := rfl,
              errors6 := rfl }⟩
      · by_cases hk5 : kind = 5#u8
        · have ht5 : byteAt (payload4 (wire p.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
          have hnolearn (cache : Pmtu4Cache) := pmtu4_no_observe_of_type cache
            (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) (by change byteAt (payload4 (wire p.val)) 0 ≠ 3; omega)
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
            refine RecvIcmp4QuotedFields.none_of fun hq => ?_
            have heq4 := hq.error_quote
            rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
          -- From a host owing nothing (`s.host` itself, or the settled one).
          have hredir_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (qx : Whole.State),
              IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
              ∃ h', Nonempty (RedirectAnswered mem c e4 e6 g4 g6 s now t link p qx hx h'
                (redirK hx = ok (.Done, h'))) := by
            intro hx qx hinvx hge hle
            obtain ⟨effx, hx1, htickPost⟩ := host_tick_val mem hx now
            have htickx := htickPost.run; have heffx := htickPost.eff_val
            have hhx1 := htickPost.host_eq
            subst hhx1
            have heffx' : effx.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [heffx]; omega
            have hinvx1 : IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx :=
              ipInv_with_now hinvx effx (by rw [heffx]; exact Nat.le_max_left _ _)
                (by have : hx.now.val < U64.max := hinvx.limitNow.2; omega)
            obtain ⟨h', hred⟩ :=
              handle_redirect_spec mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx hinvx1
                (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d_m hdm hdm_pay
                h.source hsrc msg hmsg_w h8m hcv ht5 t
            have hred_run := hred.run
            have hred_res := hred.reply
            obtain ⟨act, st', owed', hreply⟩ := hred_res
            have hans := hreply.answer
            have hrer := hreply.rerouted
            have hinv' := hreply.inv
            have hlim' := hreply.limit_last
            have hnow' := hreply.now_kept
            refine ⟨h', ⟨{
              act := act, paths := st', owed := owed', run := ?_, answer := hans,
              rerouted := hrer, inv := hinv', now_eq := by rw [hnow']; exact heffx',
              limit_last := hlim' }⟩⟩
            refine (htick_bindx hx effx _ htickx hinvx.defaults.2.1).trans ?_
            simp only [hred_run, bind_ok]
          by_cases hicmp_pos : s.host.icmp.len > 0#usize
          · obtain ⟨settled⟩ :=
              IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
            have hsettle := settled.run; have hft := settled.fitted
            have hnnil := settled.none_dropped; have hncons := settled.now_eq
            have hinv0 := settled.inv
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if settled.ring.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := settled.ring, now := settled.clock })
                 else redirK { s.host with icmp := settled.ring, now := settled.clock }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte]
              simp only [hk5, ↓reduceIte, hicmp_pos, hsettle, bind_ok]
            have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]; exact Nat.le_max_right _ _
              · rw [hncons hd]
            have hq0 := hft.stateEq
            by_cases hpos1 : settled.ring.len > 0#usize
            · refine ⟨.Done, { s.host with icmp := settled.ring, now := settled.clock }, {
                run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte],
                not_refused := trivial,
                settle := ⟨settled.drops, settled.state, {
                  runs := hft.runs,
                  q0_eq := hq0,
                  now_ticked := hncons,
                  host := ⟨{ s.host with icmp := settled.ring, now := settled.clock }, {
                      inv := hinv0, limit_last := rfl,
                      none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                      now_eq := hncons }⟩,
                  outcome := Or.inr {
                      arrival_done := rfl, limit_last := rfl, icmp_protocol := hp1v, owed_left := ?_,
                      inv := hinv0, none_dropped := fun hd => by rw [hft.same hd, hnnil hd] } }⟩ }⟩
              rw [← hft.rest]; intro hnil
              have h1 := hinv0.owed.frames_len
              rw [hnil] at h1
              have h2 : 0 < settled.ring.len.val := hpos1
              simp only [List.length_nil] at h1; omega
            · obtain ⟨h', ⟨hR⟩⟩ :=
                hredir_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 hn_ge hn_le
              have hk := hR.run; have hans := hR.answer; have hrer := hR.rerouted
              have hinv' := hR.inv; have hnow' := hR.now_eq; have hlim' := hR.limit_last
              refine ⟨.Done, h', {
                run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk,
                not_refused := trivial,
                settle := ⟨settled.drops, settled.state, {
                  runs := hft.runs,
                  q0_eq := hq0,
                  now_ticked := fun _ => hnow',
                  host := ⟨{ s.host with icmp := settled.ring, now := settled.clock }, {
                      inv := hinv0, limit_last := rfl,
                      none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                      now_eq := hncons }⟩,
                  outcome := Or.inl ?_ }⟩ }⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none hR.act [], { settled.state with paths := hR.paths, owed := hR.owed }, {
                  step := StepIcmp4Facts.step (paths := hR.paths) (owed' := hR.owed) {
                    icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                    answer := hans, rerouted := hrer,
                    state_eq := by simp [hnolearn] },
                  below := rfl,
                  above := rfl,
                  up := rfl,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow'⟩,
                  inv := hinv',
                  limit_last := hlim',
                  sent4 := by show settled.state.sent4 = q.sent4; rw [hq0],
                  errors6 := by show settled.state.errors6 = q.errors6; rw [hq0] }⟩
          · obtain ⟨h', ⟨hR⟩⟩ :=
              hredir_from s.host q hinv (le_refl _) (Nat.le_max_right _ _)
            have hk := hR.run; have hans := hR.answer; have hrer := hR.rerouted
            have hinv' := hR.inv; have hnow' := hR.now_eq; have hlim' := hR.limit_last
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte]
              simp only [hk5, ↓reduceIte, hicmp_pos]
              exact hk
            refine ⟨.Done, h', {
              run := hdeliv_ok,
              not_refused := trivial,
              settle := ⟨[], q, {
                runs := .nil rfl,
                q0_eq := rfl,
                now_ticked := (fun h => absurd rfl h),
                host := ⟨s.host, {
                    inv := hinv, limit_last := rfl,
                    none_dropped := (fun _ => rfl),
                    now_eq := (fun h => absurd rfl h) }⟩,
                outcome := Or.inl ?_ }⟩ }⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none hR.act [], { q with paths := hR.paths, owed := hR.owed }, {
                step := StepIcmp4Facts.step (paths := hR.paths) (owed' := hR.owed) {
                  icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                  answer := hans, rerouted := hrer,
                  state_eq := by simp [hnolearn] },
                below := rfl,
                above := rfl,
                up := rfl,
                down := rfl,
                time := Or.inr ⟨rfl, hnow'⟩,
                inv := hinv',
                limit_last := hlim',
                sent4 := rfl,
                errors6 := rfl }⟩
        · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
          · -- ICMPv4 error (types 3, 11, 12) → `v4.quoted`! NEVER bails out on `icmp.len > 0`!
            have htk : byteAt (payload4 (wire p.val)) 0 = 3 ∨
                byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
              rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
            have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
              rcases hkerr with rfl | rfl | rfl <;> decide
            have heq4_some : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) := by
              unfold icmp4Message errorQuote4
              rcases htk with h | h | h <;> simp [h]
            obtain ⟨act, hans⟩ := answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire p.val) (castOf link)
              d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
            let packet := wire p.val
            let cfg := hostOf c e4 e6 g4 g6
            let received := q.pmtu4.observeIcmp cfg packet (castOf link)
            have dstBytes : destination4 packet = natBytes 4 h.destination.val := by
              exact address_bytes packet 16 h.destination (by exact hwf.1) hdst
            have localEq : cfg.local4 (destination4 packet) = true ↔ IsLocal4 e4 h.destination := by
              rw [dstBytes]
              exact local4_hostOf_iff c e4 e6 g4 g6 h.destination
            have linkEq : castOf link ≠ .broadcast ↔ link ≠ .Broadcast := by
              cases link <;> simp [castOf]
            have typeEq : icmpType (payload4 packet) = 3 ↔ kind = 3#u8 := by
              change byteAt (payload4 (wire p.val)) 0 = 3 ↔ _
              rw [hbt0]
              exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
            have codeEq : icmpCode (payload4 packet) = 4 ↔ code = 4#u8 := by
              change byteAt (payload4 (wire p.val)) 1 = 4 ↔ _
              rw [hbt1]
              exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
            have mtuFloor : 68 ≤ cfg.mtu4 := by
              change 68 ≤ c.mtu.val
              have bound := hinv.cfgOk.mtu_ge
              split at bound <;> omega
            obtain ⟨slots, selected, learned, floor⟩ : ∃ slots : Std.Array PathMtu4 61#usize,
                (if kind = 3#u8 then
                   if code = 4#u8 then do
                     let (c4, local4) ← match cast with
                       | .Ours => ok (v4.Cast4.Ours, true)
                       | .Broadcast => ok (v4.Cast4.Broadcast, false)
                       | .Multicast => ok (v4.Cast4.Multicast, false)
                       | .Not => ok (v4.Cast4.Not, false)
                       | .Acquiring => ok (v4.Cast4.Acquiring, false)
                     let h2 ← if local4 then v4.fragmentation_needed mem host1 h.destination msg else ok host1
                     ok (h2, ({ cast := c4, link := link } : v4.Arrived))
                   else ok (host1, ({ cast := cast, link := link } : v4.Arrived))
                 else ok (host1, ({ cast := cast, link := link } : v4.Arrived))) =
                    ok ({ host1 with pmtu4 := slots }, ({ cast := cast, link := link } : v4.Arrived)) ∧
                IpLayerPmtu.ipv4CacheOf slots = received ∧
                ∀ row ∈ slots.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val := by
              by_cases enable : kind = 3#u8 ∧ code = 4#u8 ∧ cast = .Ours
              · obtain ⟨slots, native, cache, floor⟩ :=
                  fragmentation_needed_observed mem host1 h.destination msg h8m cfg.mtu4 mtuFloor
                    hinv.cfgOk.mtu_le hinv1.pmax.payload4 hinv1.pmtu4.2
                refine ⟨slots, ?_, ?_, floor⟩
                · simp only [enable.1, enable.2.1, enable.2.2, ↓reduceIte, bind_ok, native]
                  change (do
                    let h2 ← if true = true then ok { host1 with pmtu4 := slots } else ok host1
                    ok (h2, ({ cast := .Ours, link := link } : v4.Arrived))) = _
                  simp
                have lc := localEq.mpr (hours.mp enable.2.2).2.1
                have lk := linkEq.mpr (hours.mp enable.2.2).2.2
                have good : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 := hcv
                have msgRead : wire msg.val = payload4 packet := hmsg_w
                rw [cache, msgRead, ← hinv1.pmtu4.1, ← dstBytes]
                simp [received, Pmtu4Cache.observeIcmp, lc, lk, good, typeEq.mpr enable.1,
                  codeEq.mpr enable.2.1]
              · refine ⟨host1.pmtu4, ?_, ?_, hinv1.pmtu4.2⟩
                · by_cases k : kind = 3#u8
                  · by_cases cc : code = 4#u8
                    · have nc : cast ≠ .Ours := fun eq => enable ⟨k, cc, eq⟩
                      cases cast <;> simp [k, cc] at nc ⊢
                    · simp [k, cc]
                  · simp [k]
                · unfold received Pmtu4Cache.observeIcmp
                  dsimp only
                  split
                  · rename_i qualifies
                    have hlearn := Pmtu4Learns.of_cond qualifies
                    exact False.elim (enable ⟨typeEq.mp hlearn.icmp_type,
                      codeEq.mp hlearn.icmp_code,
                      hours.mpr ⟨haddr, localEq.mp hlearn.local_recipient, linkEq.mp hlearn.not_broadcast⟩⟩)
                  · exact hinv1.pmtu4.1.symm
            let host2 := { host1 with pmtu4 := slots }
            let q2 := { q with pmtu4 := received }
            have hinv2 : IpInv mem c e4 e6 g4 g6 { s with host := host2 } q2 :=
              { hinv1 with pmax := hinv1.pmax.frame rfl rfl rfl, pmtu4 := ⟨learned.symm, floor⟩ }
            obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
              (quoted_spec mem c e4 e6 g4 g6 hinv.cfgOk host2 s4
                (by change mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host1.v4 = _; rw [hhost1_eq]; exact hs4)
                (by change host1.v4_len.val ≤ _; rw [hhost1_eq]; exact hs4le)
                (by rw [show host2.v4_len = host1.v4_len from rfl, hhost1_eq]; exact hs4eq) h
                { cast := cast, link := link } p packet rfl hwf hhl htl httl hsrc hdst
                h8 hcast_ne haddr hours hbc)
            cases ou with
            | none =>
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host2) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true, selected, bind_ok]
                change (do
                  let out ← v4.quoted mem host2 h { cast := cast, link := link } p
                  match out with
                  | none => ok (fictionet_core.layer.Arrival.Done, host2)
                  | some e => ok (fictionet_core.layer.Arrival.Up e, host2)) = _
                simp only [hou, bind_tc_ok]
              have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
                refine RecvIcmp4QuotedFields.none_of fun hq => ?_
                have heq4 := hq.error_quote
                have hqp0 := hq.quoted_protocol
                have hup0 := hq.upper
                rw [heq4_some, Option.some.injEq] at heq4; rw [← heq4] at hqp0
                have hpr1 : hq.protocol = 1 := hq_out hq.protocol hqp0
                simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
              refine ⟨.Done, host2, {
                run := hdeliv_ok,
                not_refused := trivial,
                settle := ⟨[], q, {
                  runs := .nil rfl,
                  q0_eq := rfl,
                  now_ticked := (fun h => absurd rfl h),
                  host := ⟨s.host, {
                      inv := hinv, limit_last := rfl,
                      none_dropped := (fun _ => rfl),
                      now_eq := (fun h => absurd rfl h) }⟩,
                  outcome := Or.inl ?_ }⟩ }⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q2, {
                  step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                    icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                    answer := hans, rerouted := rerouted_refl _ _ _,
                    state_eq := by simp [q2, received, cfg, packet] },
                  below := rfl,
                  above := rfl,
                  up := rfl,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow1_max⟩,
                  inv := hinv2,
                  limit_last := hlim1_eq,
                  sent4 := rfl,
                  errors6 := rfl }⟩
            | some u =>
              obtain ⟨pr, spec_e, te, hqu⟩ := hq_out
              have hqp := hqu.delivered
              have hpr_ne1 := hqu.not_icmp
              have hsp_e := hqu.spec_dest
              have hrup := hqu.read
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Up u, host2) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true, selected, bind_ok]
                change (do
                  let out ← v4.quoted mem host2 h { cast := cast, link := link } p
                  match out with
                  | none => ok (fictionet_core.layer.Arrival.Done, host2)
                  | some e => ok (fictionet_core.layer.Arrival.Up e, host2)) = _
                simp only [hou, bind_tc_ok]
              have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
                refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
                · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true
                  rcases htk with e | e | e <;> simp [icmpError4, e]
                · change byteAt (payload4 (wire p.val)) 0 ≠ 4; omega
              have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) :=
                RecvIcmp4ErrorFields.spec {
                  accepted := hia, upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hpr_ne1],
                  quote := (payload4 (wire p.val)).drop 8, error_quote := heq4_some,
                  quoted_protocol := hqp, dest_spec := spec_e, spec_dest := hsp_e, error_eq := rfl }
              refine ⟨.Up u, host2, {
                run := hdeliv_ok,
                not_refused := trivial,
                settle := ⟨[], q, {
                  runs := .nil rfl,
                  q0_eq := rfl,
                  now_ticked := (fun h => absurd rfl h),
                  host := ⟨s.host, {
                      inv := hinv, limit_last := rfl,
                      none_dropped := (fun _ => rfl),
                      now_eq := (fun h => absurd rfl h) }⟩,
                  outcome := Or.inl ?_ }⟩ }⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) act [], q2, {
                  step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                    icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_err,
                    answer := hans, rerouted := rerouted_refl _ _ _,
                    state_eq := by simp [q2, received, cfg, packet] },
                  below := rfl,
                  above := rfl,
                  up := ⟨_, rfl, hrup, fun _ _ heq => by rw [heq] at hrup; exact False.elim hrup⟩,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow1_max⟩,
                  inv := hinv2,
                  limit_last := hlim1_eq,
                  sent4 := rfl,
                  errors6 := rfl }⟩
          · -- All other ICMPv4 kinds (`∉ {8, 5, 3, 11, 12}`): quiet!
            have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
            have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
            have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
            have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
              simp [hne3, hne11, hne12]
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte, hk5, hcond_t]
            have hne3v : byteAt (payload4 (wire p.val)) 0 ≠ 3 := fun e => hne3 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne5v : byteAt (payload4 (wire p.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne8v : byteAt (payload4 (wire p.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne11v : byteAt (payload4 (wire p.val)) 0 ≠ 11 := fun e => hne11 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne12v : byteAt (payload4 (wire p.val)) 0 ≠ 12 := fun e => hne12 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
              refine RecvIcmp4QuotedFields.none_of fun hq => ?_
              have heq4 := hq.error_quote
              rw [errorQuote4_icmp4Message_ne _ hne3v hne11v hne12v] at heq4; cases heq4
            have hans : ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) act [] q.paths := by
              by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
              · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
                · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
                    fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
                · obtain ⟨_, _, hkind⟩ := hia.2.2 none
                  obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire p.val)) h8 hkind
                  rw [← hdm_pay] at hx
                  cases hx_case : x with
                  | echo _ _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne8v
                  | destinationUnreachable _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne3v
                  | timeExceeded _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne11v
                  | parameterProblem _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne12v
                  | redirect _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.type_eq hne5v
                  | echoReply c0 id0 sq0 data0 =>
                    rw [hx_case] at hx
                    exact ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | sourceQuench c0 q0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | timestamp c0 id0 sq0 o0 r0 t0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | timestampReply c0 id0 sq0 o0 r0 t0 =>
                    rw [hx_case] at hx
                    exact ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, rfl⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | informationRequest c0 id0 sq0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | informationReply c0 id0 sq0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | unknown t0 c0 rest0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      Answer4ResponseFields.spec (now := t) {
                          x := _, dest_spec := spec_c, meaning := hx,
                          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                          received_clock := 0, transmitted_clock := 0,
                          allowed := ⟨hown_c, hdst_c, hx, rfl⟩,
                          outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
              · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
            obtain ⟨act, hans⟩ := hans
            refine ⟨.Done, host1, {
              run := hdeliv_ok,
              not_refused := trivial,
              settle := ⟨[], q, {
                runs := .nil rfl,
                q0_eq := rfl,
                now_ticked := (fun h => absurd rfl h),
                host := ⟨s.host, {
                    inv := hinv, limit_last := rfl,
                    none_dropped := (fun _ => rfl),
                    now_eq := (fun h => absurd rfl h) }⟩,
                outcome := Or.inl ?_ }⟩ }⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q, {
                step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                  icmp_protocol := hp1v, accepted := hacc, recv_icmp := hri_none,
                  answer := hans, rerouted := rerouted_refl _ _ _,
                  state_eq := by rw [pmtu4_no_observe_of_type _ _ _ _ hne3v]; cases q; simp },
                below := rfl,
                above := rfl,
                up := rfl,
                down := rfl,
                time := Or.inr ⟨rfl, hnow1_max⟩,
                inv := hinv1,
                limit_last := hlim1_eq,
                sent4 := rfl,
                errors6 := rfl }⟩
  · -- Non-ICMPv4 transport delivery (`v4.datagram`): NEVER bails out on `icmp.len > 0`!
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by
      rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    obtain ⟨dg, hdgp⟩ :=
      datagram_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq h cast link pkt
        (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst hcast_ne hcast_acq haddr hours hbc
    have hdg := hdgp.run
    have hdg_pkt := hdgp.packet_eq
    obtain ⟨spec_d, ifaces, hrecv⟩ := hdgp.received
    have hsp_d := hrecv.spec_dest
    have hif_d := hrecv.interface_addresses
    have hrdg := hrecv.read
    have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p =
        ok (.Up (.Upward (.Transport h.protocol dg)), s.host) := by
      unfold v4.deliver; simp only [hicmp_n, hp1, ↓reduceIte, hpkt_op, bind_ok, hdg]
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, {
      run := hdeliv_ok,
      not_refused := trivial,
      settle := ⟨[], q, {
        runs := .nil rfl,
        q0_eq := rfl,
        now_ticked := (fun h => absurd rfl h),
        host := ⟨s.host, {
            inv := hinv, limit_last := rfl,
            none_dropped := (fun _ => rfl),
            now_eq := (fun h => absurd rfl h) }⟩,
        outcome := Or.inl ?_ }⟩ }⟩
    refine ⟨.recv4 (wire p.val) (castOf link) (.transport (v4Protocol (wire p.val))
        (received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec_d ifaces)), q, {
        step := ⟨Or.inl (Recv4TransportFields.spec {
          accepted := hacc, protocol_eq := rfl, protocol_ne_icmp := hp1v,
          upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], dest_spec := spec_d,
          interfaces := ifaces, spec_dest := hsp_d, interface_addresses := hif_d, received := rfl }),
        fun h => hp1v h.1, fun h => absurd hwh h.2.2.2, rfl⟩,
        below := rfl,
        above := rfl,
        up := ⟨_, rfl, ⟨hpr, hrdg⟩, fun _ _ heq => by
        injection heq with heq; injection heq with _ heq; subst heq
        have htl20 : 20 ≤ v4TotalLength (wire p.val) := by
          have := hwf.fields.ihl_ge_5; have := hwf.fields.header_le_total; omega
        have hlen_dg : dg.packet.length = v4TotalLength (wire p.val) := by
          rw [hdg_pkt]; omega
        have hv4_dg : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
          rw [hdg_pkt, hpkt_w]; unfold datagram4 byteAt; rw [List.getElem?_take_of_lt (by omega)]
          exact hwf.fields.version_4
        exact ⟨by omega, hv4_dg⟩⟩,
        down := rfl,
        time := Or.inl ⟨rfl, rfl⟩,
        inv := hinv,
        limit_last := rfl,
        sent4 := rfl,
        errors6 := rfl }⟩

end IpLayerV4
