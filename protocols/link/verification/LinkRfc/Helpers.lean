import LinkArpDecode
import LinkArpEncode
import LinkEthDecode
import LinkEthEncode
import LinkEthFcs
import LinkNdPrefix
import LinkNdEmitRfc
import LinkNdOptionRfc
import LinkNdEncode
import LinkNdReceive
import LinkEthPort
import LinkArpFrame


open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec

namespace LinkRfc

/-- `writes⟦I, e, W⟧`: the emitter state `e` of `I` writes `W`, whatever
rooms the calls get. -/
local syntax "writes⟦" term ", " term ", " term "⟧" : term

local macro_rules
  | `(writes⟦$I, $e, $W⟧) => `(
    ∃ R : type_of% $e → List U8 → Prop, R $e $W ∧ ∀ e₁ (W₁ : List U8), R e₁ W₁ → ∀ out : Slice U8,
      ∃ (n : Usize) (done : Bool) (e₂ : _) (out' : Slice U8),
        emit.Emit.emit $I e₁ out = ok ((n, done), e₂, out') ∧
        n.val = min out.val.length W₁.length ∧
        out'.val = W₁.take n.val ++ out.val.drop n.val ∧
        (done = true ↔ n.val = W₁.length) ∧
        R e₂ (W₁.drop n.val))


/-- `addr⟦x⟧`: the IPv6 address whose 16 octets are `x` big-endian. -/
local syntax "addr⟦" term "⟧" : term

local macro_rules
  | `(addr⟦$x⟧) => `(Link.Nd.ip6At ((Wire.beBytes 16 ($x).val).map Link.ofWire) 0)

/-- `span⟦s, b⟧`: the octets of the span `s` of `b`. -/
local syntax "span⟦" term ", " term "⟧" : term

local macro_rules
  | `(span⟦$s, $b⟧) =>
    `(((($b).val.drop ($s).start.val).take (($s).end.val - ($s).start.val)).map Link.ofWire)

/-- `body⟦H⟧`: the RFC 4861 message body a header event stands for. -/
local syntax "body⟦" term "⟧" : term

local macro_rules
  | `(body⟦$H⟧) => `((match ($H : ndp.Header) with
    | .RouterSolicitation => .rs
    | .RouterAdvertisement hop managed other lifetime reachable retrans =>
      .ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
        (if reachable.val = 0 then none else some reachable.val)
        (if retrans.val = 0 then none else some retrans.val)
    | .NeighborSolicitation target => .ns addr⟦target⟧
    | .NeighborAdvertisement router solicited overrides target =>
      .na router solicited overrides addr⟦target⟧
    | .Redirect target destination => .redirect addr⟦target⟧ addr⟦destination⟧ : Link.Nd.Body))

/-- `opt⟦o, icmp⟧`: the RFC 4861 option value an option event stands for,
its spans read from the message `icmp`. -/
local syntax "opt⟦" term ", " term "⟧" : term

local macro_rules
  | `(opt⟦$o, $D⟧) => `((match ($o : ndp.NdOption) with
    | .SourceLinkLayer m => .sourceLinkAddr (m.val.map Link.ofWire)
    | .TargetLinkLayer m => .targetLinkAddr (m.val.map Link.ofWire)
    | .PrefixInformation p => .prefixInfo
        { prefixLength := p.prefix_len.val, onLink := p.on_link, autonomous := p.autonomous,
          validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
          preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
          prefixAddr := addr⟦p.prefix⟧ }
    | .RedirectedHeader sp =>
      .redirectedHeader (((($D).drop sp.start.val).take (sp.end.val - sp.start.val)).map Link.ofWire)
    | .Mtu m => .mtu m.val
    | .Unknown k sp =>
      .unrecognized k.val (((($D).drop sp.start.val).take (sp.end.val - sp.start.val)).map
        Link.ofWire) : Link.Nd.Option'))


/-- `CodecMeaning.Writes` is the relation `writes⟦I, e, W⟧` spells out. -/
theorem writes_iff {S : Type} (I : emit.Emit S) (e : S) (W : List U8) :
    CodecMeaning.Writes I e W ↔ writes⟦I, e, W⟧ := by
  constructor
  · intro h
    exact ⟨CodecMeaning.Writes I, h, fun _ _ hw => hw.step⟩
  · rintro ⟨R, hR, step⟩
    exact CodecMeaning.writes_of_step R step hR


/-- Every packet the spec lets a sender emit, some request encodes, and the
emitter writes exactly those octets. -/
theorem arp_encode_complete_rfc (p : Link.Arp.Packet) (b : Link.Bytes)
    (hb : Link.Arp.Encodes p b) :
    ∃ (r : arp.Request) (e : _),
      ({ hrd := r.hardware.val, pro := r.protocol.val, op := r.operation.val,
         sha := r.sender_hardware.val.map Link.ofWire,
         spa := r.sender_protocol.val.map Link.ofWire,
         tha := r.target_hardware.val.map Link.ofWire,
         tpa := r.target_protocol.val.map Link.ofWire } : Link.Arp.Packet) = p ∧
      arp.encode r = ok (some e) ∧
      writes⟦parse.Seq.Insts.Fictionet_codecEmitEmit
        (emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
        (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
          (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
              emit.PutBytes.Insts.Fictionet_codecEmitEmit))), e, b.map Link.toWire⟧ := by
  obtain ⟨hp, rfl⟩ := hb
  obtain ⟨r, e, hr, he, hw⟩ := LinkArpEncode.arpEncodeComplete p hp
  exact ⟨r, e, hr, he, (writes_iff _ _ _).mp hw⟩


/-- The pad `canonical` adds is zeros. -/
theorem canonical_zero_padded (r : ethernet.Request) :
    Link.Eth.ZeroPadded (LinkEthEncode.requestOf r) (LinkEthEncode.canonical r) :=
  ⟨_, fun _ hx => (List.eq_of_mem_replicate hx), rfl⟩


/-- An IPv6 address read from its 16 octets is `LinkWire.ip6` of their
number. -/
theorem ip6At_beBytes (n : Nat) :
    Link.Nd.ip6At ((Wire.beBytes 16 n).map Link.ofWire) 0 = LinkWire.ip6 n := by
  apply Vector.ext
  intro i hi
  simp [Link.Nd.ip6At, LinkWire.ip6, List.getD_eq_getElem?_getD]

/-- A received Prefix Information option of a valid Prefix Length is
delivered with the prefix the receiver means: the bits after the Prefix
Length cleared (RFC 4861 section 4.6.2, `Link.Nd.maskPrefix`); its other
fields as received. -/
theorem nd_received_prefix_rfc (header : ndp.Header) (info : ndp.PrefixInformation)
    (valid : info.prefix_len.val ≤ 128) :
    ∃ value, ndp.received_option header (.PrefixInformation info) =
        ok (.Ok (.PrefixInformation { info with «prefix» := value })) ∧
      Link.Nd.ip6At ((Wire.beBytes 16 value.val).map Link.ofWire) 0 =
        Link.Nd.maskPrefix (Link.Nd.ip6At ((Wire.beBytes 16 info.prefix.val).map Link.ofWire) 0)
          info.prefix_len.val := by
  obtain ⟨value, h, hv⟩ := LinkNdPrefix.received_prefix_refines header info valid
  exact ⟨value, h, by rw [ip6At_beBytes, ip6At_beBytes]; exact hv⟩


theorem body_eq (H : ndp.Header) : LinkNdValidate.bodyView H = body⟦H⟧ := by
  cases H <;> simp [LinkNdValidate.bodyView, ip6At_beBytes]

theorem opt_eq (D : List U8) (o : ndp.NdOption) : LinkNdOptionRead.meaning D o = opt⟦o, D⟧ := by
  cases o <;> rfl

/-- The receiver's answers, and the envelope, in the spec's terms: what
`received_receives` and `received_rejects` take. -/

theorem envelope_fields (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = addr⟦env.source⟧) (hdst : ip.dst = addr⟦env.destination⟧)
    (hext : ip.extensionHeaders.length = env.extension_length.val)
    (hcd : ip.checksumDestination = env.checksum_destination.map (fun x => addr⟦x⟧)) :
    ip.src = LinkWire.ip6 env.source.val ∧ ip.dst = LinkWire.ip6 env.destination.val ∧
      Wire.beBytes 16 env.source.val = ip.src.toList.map Link.toWire ∧
      Wire.beBytes 16 (LinkNdChecksum.destination env).val =
        ip.pseudoDestination.toList.map Link.toWire := by
  rw [ip6At_beBytes] at hsrc hdst
  refine ⟨hsrc, hdst, by rw [hsrc, LinkWire.ip6_bytes], ?_⟩
  unfold LinkNdChecksum.destination Link.Nd.IpFields.pseudoDestination
  by_cases he : env.extension_length = 0#usize
  · have hz : ip.extensionHeaders.isEmpty = true := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hext, he]; rfl
    simp [he, hz, hdst]
  · have hz : ip.extensionHeaders.isEmpty = false := by
      cases h : ip.extensionHeaders.isEmpty
      · rfl
      · rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hext] at h
        exact absurd (UScalar.eq_of_val_eq (by simpa using h)) he
    simp only [he, ↓reduceIte, hz, Bool.false_eq_true, hcd, hdst]
    cases env.checksum_destination <;> simp [ip6At_beBytes]

/-! ## The frame check sequence (IEEE 802.3 clauses 3.2.9, 3.4, 4.2.4.2.1, 4.2.9) -/

/-- The FCS of a frame of at least four octets (every frame has 60): the
four octets of clause 3.2.9's CRC, x^31 first in transmission order. -/
theorem eth_fcs_rfc (frame : Slice U8) (h : 4 ≤ frame.val.length) :
    ∃ a, ethernet.fcs frame = ok a ∧
      a.val.map Link.ofWire = Link.Eth.fcsOctets (frame.val.map Link.ofWire) :=
  LinkEthFcs.fcs_spec frame h


namespace LinkRfcInternal

theorem sent_header_env_ok (H : ndp.Header) (env : ndp.Envelope)
    (hsent : ndp.sent_header H env = ok (.Ok ())) :
    env.destination ≠ 0#u128 ∧ env.destination ≠ 1#u128 ∧ env.source ≠ 1#u128 := by
  unfold ndp.sent_header at hsent
  by_cases hd0 : env.destination = 0#u128
  · simp [hd0] at hsent
  · by_cases hd1 : env.destination = 1#u128
    · simp [hd1] at hsent
    · by_cases hs1 : env.source = 1#u128
      · simp [hd0, hd1, hs1] at hsent
      · exact ⟨hd0, hd1, hs1⟩

theorem sent_header_ra_reachable (hop : U8) (managed other : Bool)
    (lifetime : U16) (reachable retrans : U32) (env : ndp.Envelope)
    (hsent : ndp.sent_header (.RouterAdvertisement hop managed other lifetime reachable retrans) env = ok (.Ok ())) :
    reachable.val ≤ 3600000 := by
  obtain ⟨hd0, hd1, hs1⟩ := sent_header_env_ok _ env hsent
  unfold ndp.sent_header at hsent
  simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hsent
  split_ifs at hsent with h1 h2
  · simp only [ok.injEq] at hsent; cases hsent
  · simp only [ok.injEq] at hsent; cases hsent
  · scalar_tac

theorem sent_header_ns_ok (target : U128) (env : ndp.Envelope)
    (hsent : ndp.sent_header (.NeighborSolicitation target) env = ok (.Ok ())) :
    target ≠ 0#u128 ∧ target ≠ 1#u128 := by
  obtain ⟨hd0, hd1, hs1⟩ := sent_header_env_ok _ env hsent
  unfold ndp.sent_header at hsent
  simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hsent
  split at hsent
  · simp only [ok.injEq] at hsent; cases hsent
  · simp only [ok.injEq] at hsent; cases hsent
  · exact ⟨‹_›, ‹_›⟩

theorem ip6_isLoopback (x : U128) :
    Link.Nd.isLoopback (LinkWire.ip6 x.val) = decide (x = 1#u128) := by
  have h1 : Link.Nd.loopback = LinkWire.ip6 1 := by decide
  rw [Link.Nd.isLoopback, h1]
  by_cases hx : x = 1#u128
  · subst hx; simp
  · have hne : LinkWire.ip6 x.val ≠ LinkWire.ip6 1 := by
      intro heq
      have hb := congrArg (fun v : Link.Nd.Ip6 => v.toList.map Link.toWire) heq
      rw [LinkWire.ip6_bytes x.val, LinkWire.ip6_bytes 1] at hb
      have hv := congrArg Wire.beNat hb
      rw [Wire.beNat_beBytes, Wire.beNat_beBytes,
        Nat.mod_eq_of_lt (by have := x.hmax; simpa [U128.max, U128.numBits] using this),
        Nat.mod_eq_of_lt (by decide)] at hv
      exact hx (UScalar.eq_of_val_eq hv)
    simp [hx, hne]


end LinkRfcInternal

end LinkRfc
