import DhcpEngine.Effect.Client.Encode.Conform
import DhcpEngine.Lemmas.Client.View

/-! # Every message the client sends conforms

`Client::new` accepts a configuration only after its checks (`new_accepted`
gives `Accepted` of the configuration and its values arena). A send the
client builds (`Client::message`, and `emit_selected`, which only replaces
the 'xid') has the shape `Shaped` describes: its lease option is the
configured one, and a DHCPDECLINE or DHCPRELEASE carries its diagnostic
without the request list, the extras and the lease. `send_room`: such a
send's options fit `MAX_SEND` octets, by the bound `sends_fit` checks.

`send_conforms`: `Send::encode` into any buffer of at least
`MAX_SEND` (548) octets succeeds, and the octets it returns are a
`Dhcp.Conforms` encoding of the send's spec message (`DhcpEngineSend.sendToMessage`) that fits its
IPv4 datagram (`Dhcp.DatagramSizeOk`), RFC 2131 sections 2 and 4.1, RFC
2132, RFC 3396, RFC 768 and RFC 791 section 3.1. `message_conforms` states
it for `Client::message`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The shape of a send the client builds: its lease option, when present,
is the configured one, and a send with a diagnostic (DHCPDECLINE,
DHCPRELEASE) carries no request list, extras or lease. -/
structure Shaped (cfg : ClientConfig) (s : Send) : Prop where
  lease : s.lease_time = none ∨ s.lease_time = cfg.requested_lease
  diagnostic : s.diagnostic ≠ .None → s.prl = .Omitted ∧ s.extras = false ∧ s.lease_time = none

/-- `Client::message` builds sends of this shape. -/
theorem expectedSend_shaped {B M V D W S : Type _} {OFFERS OUT : Usize}
    (self : Client B M V D W S OFFERS OUT) (secs : U16) (kind : Kind) :
    Shaped self.config (DhcpEngineSend.expectedSend self secs kind) := by
  cases kind <;> exact ⟨by simp [DhcpEngineSend.expectedSend],
    by simp [DhcpEngineSend.expectedSend]⟩

/-- Replacing the 'xid' keeps the shape. -/
theorem shaped_xid {cfg : ClientConfig} {s : Send} (h : Shaped cfg s) (x : U32) :
    Shaped cfg { s with xid := x } :=
  ⟨h.lease, h.diagnostic⟩

/-- `Client::message`: a send of the shape `Shaped`. -/
theorem message_shaped {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M V D W S) (self : Client B M V D W S OFFERS OUT) (kind : Kind) (send : Send)
    (hmsg : Client.message asRef cl inst self kind = ok send) : Shaped self.config send := by
  obtain ⟨secs, send', -, hm, -, hs⟩ := DhcpEngineSend.message_spec asRef cl inst self kind
  rw [hm, Result.ok.injEq] at hmsg
  rw [← hmsg, hs]
  exact expectedSend_shaped self secs kind

/-! ## The options fit a datagram -/

theorem octs_eq {n : Nat} (h : octs n ≤ 65507) : minTlvCost n = octs n := by
  unfold octs at h ⊢
  by_cases hn : 65507 < n
  · simp only [hn, ↓reduceIte] at h; omega
  · simp only [hn, ↓reduceIte]

theorem cost_mono {a b : Nat} (h : a ≤ b) : minTlvCost a ≤ minTlvCost b := by
  unfold minTlvCost
  split <;> split <;> omega

theorem optBytes_len_le {c : UInt8} {o : Option Dhcp.Bytes} {k : Nat}
    (h : ∀ v, o = some v → minTlvCost v.length ≤ k) : (optBytes c o).length ≤ k := by
  cases o with
  | none => simp [optBytes]
  | some v => rw [optBytes_length]; exact h v rfl

theorem id_len_le {cfg : ClientConfig} {vals : List U8} (hacc : Accepted cfg vals) :
    (optBytes 61 ((DhcpEngineSend.clientIdOf cfg vals).map DhcpEngineSend.specBytes)).length ≤
      idOcts cfg := by
  have hfit := hacc.fits
  have hle : idOcts cfg ≤ 65507 := by omega
  apply optBytes_len_le
  intro v hv
  unfold DhcpEngineSend.clientIdOf at hv
  unfold idOcts at hle ⊢
  cases hc : cfg.client_id with
  | Absent => simp [hc] at hv
  | Hardware =>
    simp only [hc, Option.map_some, Option.some.injEq] at hv hle ⊢
    subst hv
    rw [← octs_eq hle]
    apply Nat.le_of_eq
    congr 1
    simp only [DhcpEngineSend.specBytes, List.length_map, List.length_cons]
    omega
  | Octets sp =>
    simp only [hc, Option.map_some, Option.some.injEq] at hv hle ⊢
    subst hv
    obtain ⟨-, hin⟩ := hacc.id_octets sp hc
    rw [← octs_eq hle]
    simp only [DhcpEngineSend.specBytes, List.length_map, spanOctets_length vals sp hin]
    exact le_refl _

theorem prl_len_le {cfg : ClientConfig} {vals : List U8} (hacc : Accepted cfg vals) (s : Send) :
    (optBytes 55 (prlValue s cfg vals)).length ≤ spanOcts cfg.prl := by
  have hfit := hacc.fits
  have hle : spanOcts cfg.prl ≤ 65507 := by omega
  apply optBytes_len_le
  intro v hv
  unfold prlValue at hv
  unfold spanOcts at hle ⊢
  cases hp : cfg.prl with
  | none => cases hs : s.prl <;> simp [hs, hp] at hv
  | some sp =>
    simp only [hp] at hle ⊢
    obtain ⟨hin, -, -⟩ := hacc.prl sp hp
    rw [← octs_eq hle]
    cases hs : s.prl with
    | Omitted => simp [hs] at hv
    | Configured =>
      simp only [hs, hp, Option.map_some, Option.some.injEq] at hv
      subst hv
      simp only [DhcpEngineSend.specBytes, List.length_map, spanOctets_length vals sp hin]
      exact le_refl _
    | Filtered =>
      simp only [hs, hp, Option.map_some, Option.some.injEq] at hv
      subst hv
      simp only [DhcpEngineSend.specBytes, List.length_map]
      apply cost_mono
      rw [← spanOctets_length vals sp hin]
      exact List.length_filter_le _ _

theorem vendor_len_le {cfg : ClientConfig} {vals : List U8} (hacc : Accepted cfg vals)
    (s : Send) :
    (optBytes 60 (if s.extras then cfg.vendor_class.map (fun sp =>
      DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals sp)) else none)).length ≤
        spanOcts cfg.vendor_class := by
  have hfit := hacc.fits
  have hle : spanOcts cfg.vendor_class ≤ 65507 := by omega
  apply optBytes_len_le
  intro v hv
  unfold spanOcts at hle ⊢
  cases hx : s.extras
  · simp [hx] at hv
  cases hp : cfg.vendor_class with
  | none => simp [hx, hp] at hv
  | some sp =>
    simp only [hx, hp, ↓reduceIte, Option.map_some, Option.some.injEq] at hv hle ⊢
    subst hv
    obtain ⟨hin, -⟩ := hacc.vendor sp hp
    rw [← octs_eq hle]
    simp only [DhcpEngineSend.specBytes, List.length_map, spanOctets_length vals sp hin]
    exact le_refl _

theorem maxsize_len_le (cfg : ClientConfig) (s : Send) :
    (optBytes 57 (if s.extras then some (DhcpEngineSend.be16Bytes cfg.maximum_size)
      else none)).length ≤ 4 := by
  apply optBytes_len_le
  intro v hv
  cases hx : s.extras
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte, Option.some.injEq] at hv
    subst hv
    simp [DhcpEngineSend.be16Bytes, minTlvCost]

theorem address_len_le (c : UInt8) (a : Option U32) :
    (optBytes c (a.map DhcpEngineSend.be32Bytes)).length ≤ 6 := by
  apply optBytes_len_le
  intro v hv
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hv
  simp [DhcpEngineSend.be32Bytes, minTlvCost]

theorem lease_len_le {cfg : ClientConfig} {s : Send} (hsh : Shaped cfg s) :
    (optBytes 51 (s.lease_time.map (fun d =>
      DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d)))).length ≤ leaseOcts cfg := by
  apply optBytes_len_le
  intro v hv
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hv
  rcases hsh.lease with h | h
  · rw [h] at hd; cases hd
  · rw [h] at hd
    simp only [leaseOcts, hd]
    simp [DhcpEngineSend.be32Bytes, minTlvCost]

theorem diagnostic_len_le (d : Diagnostic) :
    (optBytes 56 (DhcpEngineSend.diagnosticBytes d)).length ≤ 16 := by
  cases d <;> simp [DhcpEngineSend.diagnosticBytes, optBytes, chunksBytes_length, minTlvCost]

/-- A send of the client's shape fits a datagram with its options and
'end' (`sends_fit`). -/
theorem send_room {cfg : ClientConfig} {vals : List U8} (hacc : Accepted cfg vals) (s : Send)
    (hsh : Shaped cfg s) : 241 + (encBytes s cfg vals).length ≤ 548 := by
  have hfit := hacc.fits
  have h53 : (optBytes 53 (some [(DhcpEngineSend.sendTypeToMessageType s.kind).code])).length = 3 := by
    rw [optBytes_length]; simp [minTlvCost]
  have h61 := id_len_le hacc
  have h50 := address_len_le 50 s.requested_ip
  have h54 := address_len_le 54 s.server_id
  have h51 := lease_len_le hsh
  have h55 := prl_len_le hacc s
  have h57 := maxsize_len_le cfg s
  have h60 := vendor_len_le hacc s
  have h56 := diagnostic_len_le s.diagnostic
  simp only [encBytes, extrasBytes, List.length_append]
  by_cases hd : s.diagnostic = .None
  · have h56' : (optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic)).length = 0 := by
      rw [hd]; rfl
    omega
  · obtain ⟨hp, hx, hl⟩ := hsh.diagnostic hd
    have h55' : (optBytes 55 (prlValue s cfg vals)).length = 0 := by
      simp [prlValue, hp, optBytes]
    have h57' : (optBytes 57 (if s.extras then some (DhcpEngineSend.be16Bytes cfg.maximum_size)
        else none)).length = 0 := by simp [hx, optBytes]
    have h60' : (optBytes 60 (if s.extras then cfg.vendor_class.map (fun sp =>
        DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals sp)) else none)).length = 0 := by
      simp [hx, optBytes]
    have h51' : (optBytes 51 (s.lease_time.map (fun d =>
        DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d)))).length = 0 := by
      simp [hl, optBytes]
    omega

/-! ## From `Client::new` and `Client::message` -/

/-- `Client::new` accepts a configuration only when `Accepted` holds of it
and its values arena, which the client keeps. -/
theorem new_accepted {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M V D W S) (config : ClientConfig) (arenas : Arenas M V D W S)
    (c0 : Client B M V D W S OFFERS OUT)
    (h : Client.new OFFERS OUT asRef cl inst config arenas = ok (some c0)) :
    ∃ vals, inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref arenas.values = ok vals ∧
      Accepted config vals.val ∧ c0.config = config ∧ c0.arenas = arenas := by
  unfold Client.new at h
  by_cases h0 : OFFERS = 0#usize
  · simp [h0] at h
  simp only [h0, ↓reduceIte] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨defaults, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨s1, -, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨need, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, -, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  obtain ⟨hr, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨fm, -, h⟩ := bind_eq_ok h
  obtain ⟨a, -, h⟩ := bind_eq_ok h
  obtain ⟨q, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  exact ⟨s, hs, accepted_of_checks config OUT s defaults s1 hb hb2 hb3, rfl, rfl⟩
/-- Option 61 of a send's spec message is the configured client identifier
(RFC 2132 section 9.14), as the spec state reads it. -/
theorem sendToMessage_clientId (cfg : ClientConfig) (vals : List U8) (s : Send) :
    (DhcpEngineSend.sendToMessage cfg vals s).opts 61 =
      (DhcpEngineSend.clientIdOf cfg vals).map DhcpEngineClient.ofBytes := by
  simp only [DhcpEngineSend.sendToMessage]
  rfl

/-! ## The octets of a send -/

/-- Every send of the client's shape, from a configuration and values arena
`Client::new` accepts, encoded into any buffer of at least
`MAX_SEND` (548) octets: `Send::encode` succeeds, and its octets are a
`Conforms` encoding of the send's spec message that fits its IPv4
datagram. -/
theorem send_conforms (cfg : ClientConfig) (values out : Slice U8)
    (hacc : Accepted cfg values.val) (hout : 548 ≤ out.val.length) (s : Send)
    (hsh : Shaped cfg s) :
    ∃ n out', Send.encode s cfg values out = ok (some n, out') ∧
      Dhcp.Conforms ((out'.val.take n.val).map ofW)
        (DhcpEngineSend.sendToMessage cfg values.val s) ∧
      Dhcp.DatagramSizeOk ((out'.val.take n.val).map ofW) (DhcpEngineSend.sendToDest s) := by
  have hroom := send_room hacc s hsh
  obtain ⟨n, out', henc, hn, hconf⟩ :=
    encoded_conforms s cfg values out hacc (by omega) (by omega)
  refine ⟨n, out', henc, hconf, ?_⟩
  refine ⟨le_refl 20, show 20 ≤ 60 by decide, show 20 % 4 = 0 by decide, ?_⟩
  show ((out'.val.take n.val).map ofW).length + 20 + 8 ≤ 65535
  simp only [List.length_map, List.length_take]
  omega

/-- `Client::message`, and the same send with the 'xid' `emit_selected`
gives it: every message the client sends, from a configuration and values
arena `Client::new` accepted, encoded into any buffer of at least
`MAX_SEND` (548) octets, is a `Conforms` encoding of its spec message
that fits its IPv4 datagram. -/
theorem message_conforms {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M V D W S) (self : Client B M V D W S OFFERS OUT) (kind : Kind) (send : Send)
    (values out : Slice U8) (hacc : Accepted self.config values.val)
    (hout : 548 ≤ out.val.length)
    (hmsg : Client.message asRef cl inst self kind = ok send) (xid : Option U32) :
    let s := match xid with
      | none => send
      | some x => { send with xid := x }
    ∃ n out', Send.encode s self.config values out = ok (some n, out') ∧
      Dhcp.Conforms ((out'.val.take n.val).map ofW)
        (DhcpEngineSend.sendToMessage self.config values.val s) ∧
      Dhcp.DatagramSizeOk ((out'.val.take n.val).map ofW) (DhcpEngineSend.sendToDest s) := by
  have hsh := message_shaped asRef cl inst self kind send hmsg
  cases xid with
  | none => exact send_conforms self.config values out hacc hout send hsh
  | some x => exact send_conforms self.config values out hacc hout _ (shaped_xid hsh x)

/-- The run view's buffer (`DhcpClientView.sendBuffer`, 1500 octets) holds
every send `MAX_SEND` bounds. -/
theorem sendBuffer_length : 548 ≤ DhcpClientView.sendBuffer.val.length := by
  unfold DhcpClientView.sendBuffer
  rw [Slice.from_val, List.length_replicate, DhcpClientView.sendBufferBytes]
  decide

/-- `send_conforms` for the octets the run view reads (`DhcpClientView.bytesOf`,
`Send::encode` into `DhcpClientView.sendBuffer`): every send of the client's
shape, from a configuration and values arena `Client::new` accepts, is a
`Conforms` encoding of its spec message that fits its IPv4 datagram. -/
theorem send_conforms_view (cfg : ClientConfig) (values : Slice U8)
    (hacc : Accepted cfg values.val) (s : Send) (hsh : Shaped cfg s) :
    Dhcp.Conforms (DhcpClientView.bytesOf cfg values s)
        (DhcpEngineSend.sendToMessage cfg values.val s) ∧
      Dhcp.DatagramSizeOk (DhcpClientView.bytesOf cfg values s)
        (DhcpEngineSend.sendToDest s) := by
  obtain ⟨n, out', henc, hconf, hsize⟩ :=
    send_conforms cfg values DhcpClientView.sendBuffer hacc sendBuffer_length s hsh
  have hb : DhcpClientView.bytesOf cfg values s = (out'.val.take n.val).map ofW := by
    simp only [DhcpClientView.bytesOf, henc, Result.match.ok]
    rfl
  rw [hb]
  exact ⟨hconf, hsize⟩

end DhcpClientEncode
