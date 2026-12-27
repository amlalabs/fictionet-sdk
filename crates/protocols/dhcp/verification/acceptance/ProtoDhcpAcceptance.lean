import RfcAcceptance
import DhcpRfc
import DhcpRfcCheck

/-! # RFC acceptance: the DHCP codec

The top theorems of `crates/protocols/dhcp` (`DhcpRfc`), each checked against the
DHCP spec (`rfc/dhcp`, `DhcpProtoSpec`). Each mutant gives a wrong answer
that the spec rules out on the DHCPDISCOVER of the spec's examples
(`DhcpRfcCheck.discoverWire`), or on one small option area. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

#rfc_acceptance DhcpRfc.decoder_rfc
  (witness := trivial)
  (mutant dhcp.decode := fun _ => ok (.Err .TooShort))
  (refutes := DhcpRfcCheck.tooShort_wrong _ (by
    simp only [DhcpRfcCheck.discover_length, ↓reduceDIte, Result.match.ok]))
  (pin := 9418350796145518168)

#rfc_acceptance DhcpRfc.conforms_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_conforms
    exact ⟨_, m, hm, trivial⟩)
  (mutant dhcp.decode := fun _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_conforms
    have hv := h _ m hm
    simp only [DhcpRfcCheck.discover_length, ↓reduceDIte, Result.match.ok, reduceCtorEq] at hv)
  (pin := 10968353854564650472)

#rfc_acceptance DhcpRfc.decode_rfc
  (witness := ⟨DhcpRfcCheck.sl [], trivial⟩)
  (mutant dhcp.decode := fun _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h DhcpRfcCheck.discoverWire
    rw [Result.ok.injEq] at hr
    subst hr
    have hv' : Dhcp.decode (DhcpRfcCheck.discoverWire.val.map
        (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8))) = .error .tooShort := hv
    rw [DhcpRfcCheck.discover_bytes] at hv'
    obtain ⟨rd, hd, -⟩ := DhcpRfcCheck.discover_read
    rw [hd] at hv'
    cases hv')
  (pin := 15728513213556477243)

#rfc_acceptance DhcpRfc.option_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, DhcpRfcCheck.discoverWire, m, 53#u8, hm, le_refl _, trivial⟩)
  (mutant dhcp.option := fun _ _ _ out => ok (.Absent, out))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, r, out', hrd, ho, hv⟩ :=
      h DhcpRfcCheck.discoverWire DhcpRfcCheck.discoverWire m 53#u8 hm (le_refl _)
    rw [Result.ok.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [DhcpRfcCheck.discover_bytes] at hrd
    have hv' : rd.msg.opts 53 = none := hv
    rw [(DhcpRfcCheck.discover_facts hrd).2.1] at hv'
    cases hv')
  (pin := 9059463743061550596)

#rfc_acceptance DhcpRfc.locate_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, DhcpRfcCheck.discoverWire, m, DhcpRfcCheck.emptyIndex, 53#u8, hm, le_refl _, trivial⟩)
  (mutant dhcp.locate := fun _ _ _ _ out => ok (.Absent, out))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, idx', r, out', hrd, -, -, hl, hv⟩ := h DhcpRfcCheck.discoverWire
      DhcpRfcCheck.discoverWire m DhcpRfcCheck.emptyIndex 53#u8 hm (le_refl _)
    rw [Result.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rw [DhcpRfcCheck.discover_bytes] at hrd
    have hv' : rd.msg.opts 53 = none := hv
    rw [(DhcpRfcCheck.discover_facts hrd).2.1] at hv'
    cases hv')
  (pin := 15877088520001328409)

#rfc_acceptance DhcpRfc.direction_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, m, hm, trivial⟩)
  (mutant dhcp.Message.direction_ok := fun _ => ok false)
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, v, hrd, hv, hvi⟩ := h DhcpRfcCheck.discoverWire m hm
    rw [Result.ok.injEq] at hv
    subst hv
    rw [DhcpRfcCheck.discover_bytes] at hrd
    rw [(DhcpRfcCheck.discover_facts hrd).1] at hvi
    simp at hvi)
  (pin := 14863373482942113433)

#rfc_acceptance DhcpRfc.flags_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, m, hm, trivial⟩)
  (mutant dhcp.Header.broadcast := fun _ => ok false)
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, r, hrd, hb, -⟩ := h DhcpRfcCheck.discoverWire m hm
    rw [Result.ok.injEq] at hb
    rw [DhcpRfcCheck.discover_bytes] at hrd
    rw [(DhcpRfcCheck.discover_facts hrd).2.2] at hb
    cases hb)
  (pin := 14515579980377698249)

#rfc_acceptance DhcpRfc.scan_rfc
  (witness := ⟨DhcpRfcCheck.sl [], 0#usize, 0#usize, le_refl _, by simp, trivial⟩)
  (mutant dhcp.scan := fun _ _ _ => ok dhcp.Area.START)
  (refutes := by
    intro h
    obtain ⟨a, ha, hstop, -⟩ := h (DhcpRfcCheck.sl [255#u8]) 0#usize 1#usize (by simp) (by simp)
    rw [Result.ok.injEq] at ha
    subst ha
    have hs : (Dhcp.scan [255]).stop = .ended [] := by decide +kernel
    change dhcp.Area.stop dhcp.Area.START = ok (match (Dhcp.scan [255]).stop with
      | .ended _ => dhcp.Stop.Ended
      | .unterminated => .Unterminated
      | .overrun => .Overrun) at hstop
    rw [hs, DhcpDerived.stop_spec] at hstop
    simp [DhcpArea.area_START_eq] at hstop)
  (pin := 17795501795325209400)

#rfc_acceptance DhcpRfc.message_type_rfc
  (witness := ⟨0#u8, trivial⟩)
  (mutant dhcp.MessageType.of := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h 1#u8
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    decide)
  (pin := 1802661737976974588)

#rfc_acceptance DhcpRfc.from_client_rfc
  (witness := ⟨.Discover, trivial⟩)
  (mutant dhcp.MessageType.from_client := fun _ => ok false)
  (refutes := by
    intro h
    have hv := h .Discover
    rw [Result.ok.injEq] at hv
    revert hv
    decide)
  (pin := 14019699776687053580)

#rfc_acceptance DhcpRfc.overload_rfc
  (witness := ⟨.None, trivial⟩)
  (mutant dhcp.Overload.file := fun _ => ok false)
  (refutes := by
    intro h
    have hv := (h .File).1
    rw [Result.ok.injEq] at hv
    revert hv
    decide)
  (pin := 2961734393882103134)

#rfc_acceptance DhcpRfc.option_length_ok_rfc
  (witness := ⟨1#u8, 4#usize, trivial⟩)
  (mutant dhcp.option_length_ok := fun _ _ => ok false)
  (refutes := by
    intro h
    have hv := h 1#u8 4#usize
    rw [Result.ok.injEq] at hv
    revert hv
    decide)
  (pin := 191608479010173274)

#rfc_acceptance DhcpRfc.option_valid_rfc
  (witness := ⟨53#u8, DhcpRfcCheck.sl [1#u8], by simp; scalar_tac, trivial⟩)
  (mutant dhcp.option_valid := fun _ _ => ok false)
  (refutes := by
    intro h
    have hv := h 53#u8 (DhcpRfcCheck.sl [1#u8]) (by simp; scalar_tac)
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 2703905127157822356)

#rfc_acceptance DhcpRfc.option_defined_rfc
  (witness := ⟨43#u8, trivial⟩)
  (mutant dhcp.option_defined := fun _ => ok false)
  (refutes := by
    intro h
    have hv := h 43#u8
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 936542946971250392)

#rfc_acceptance DhcpRfc.encapsulated_rfc
  (witness := ⟨DhcpRfcCheck.sl [1#u8, 1#u8, 7#u8, 255#u8], trivial⟩)
  (mutant dhcp.encapsulated := fun _ => ok true)
  (refutes := by
    intro h
    have hv := h (DhcpRfcCheck.sl [1#u8])
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 8969296387085351634)

#rfc_acceptance DhcpRfc.text_nul_free_rfc
  (witness := ⟨DhcpRfcCheck.replyFixed, DhcpRfcCheck.sl [], DhcpRfcCheck.sl [],
    DhcpRfcCheck.slOpt [], DhcpRfcCheck.sl [], by intro j hj; simp at hj, by simp, trivial⟩)
  (mutant dhcp.text_nul_free := fun _ _ => ok false)
  (refutes := by
    intro h
    obtain ⟨b, hb, hiff⟩ := h DhcpRfcCheck.replyFixed (DhcpRfcCheck.sl []) (DhcpRfcCheck.sl [])
      (DhcpRfcCheck.slOpt []) (DhcpRfcCheck.sl []) (by intro j hj; simp at hj) (by simp)
    rw [Result.ok.injEq] at hb
    subst hb
    have htnf : Dhcp.TextNulFree ({
        op := if DhcpRfcCheck.replyFixed.header.op = 1#u8 then .bootRequest else .bootReply
        htype := ⟨UScalar.bv DhcpRfcCheck.replyFixed.header.htype⟩
        hlen := ⟨UScalar.bv DhcpRfcCheck.replyFixed.header.hlen⟩
        hops := ⟨UScalar.bv DhcpRfcCheck.replyFixed.header.hops⟩
        xid := UInt32.ofNat DhcpRfcCheck.replyFixed.header.xid.val
        secs := UInt16.ofNat DhcpRfcCheck.replyFixed.header.secs.val
        broadcast := decide (32768 ≤ DhcpRfcCheck.replyFixed.header.flags.val)
        reservedFlags := UInt16.ofNat (DhcpRfcCheck.replyFixed.header.flags.val % 32768)
        ciaddr := UInt32.ofNat DhcpRfcCheck.replyFixed.header.ciaddr.val
        yiaddr := UInt32.ofNat DhcpRfcCheck.replyFixed.header.yiaddr.val
        siaddr := UInt32.ofNat DhcpRfcCheck.replyFixed.header.siaddr.val
        giaddr := UInt32.ofNat DhcpRfcCheck.replyFixed.header.giaddr.val
        chaddr := DhcpRfcCheck.replyFixed.chaddr.val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8))
        sname := if Dhcp.usesSname (match DhcpRfcCheck.replyFixed.overload with
            | .None => none | .File => some .file | .Sname => some .sname | .Both => some .both)
          then .options
          else .text ((DhcpRfcCheck.sl []).val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)))
        file := if Dhcp.usesFile (match DhcpRfcCheck.replyFixed.overload with
            | .None => none | .File => some .file | .Sname => some .sname | .Both => some .both)
          then .options
          else .text ((DhcpRfcCheck.sl []).val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)))
        opts := fun c =>
          ((DhcpRfcCheck.slOpt []).val.find? (fun (e : dhcp.OptionEntry) => (⟨UScalar.bv e.code⟩ : UInt8) == c)).map
            (fun e => ((DhcpRfcCheck.sl []).val.slice e.start.val (e.start.val + e.len.val)).map
              (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)))
      } : Dhcp.Message) := by
      intro c v _ hm
      simp at hm
    exact Bool.noConfusion (hiff.mpr htnf))
  (pin := 12272647128397312923)

#rfc_acceptance DhcpRfc.encoder_rfc
  (witness := trivial)
  (mutant dhcp.encode_message := fun _ _ _ _ _ out => ok (.Err .NoRoom, out))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_conforms
    have hv := h.2 m ⟨Dhcp.Examples.discover, hm⟩
    dsimp only at hv
    simp only [Result.match.ok, dite_eq_ite, ite_self, Option.isSome_none, Bool.false_eq_true] at hv)
  (pin := 15808289633241310834)

#rfc_acceptance DhcpRfc.encode_rfc
  (witness := by
    obtain ⟨len, out', hok⟩ := DhcpRfcCheck.reply_direct_witness
    exact ⟨DhcpRfcCheck.replyFixed, DhcpRfcCheck.sl [], DhcpRfcCheck.sl [],
      DhcpRfcCheck.replyOpts, DhcpRfcCheck.replyVals, DhcpRfcCheck.out300, out', len, hok, trivial⟩)
  (mutant dhcp.encode_message := fun _ _ _ _ _ out => ok (.Ok 0#usize, out))
  (refutes := by
    intro h
    have hconf := (h DhcpRfcCheck.replyFixed (DhcpRfcCheck.sl []) (DhcpRfcCheck.sl [])
      (DhcpRfcCheck.slOpt []) (DhcpRfcCheck.sl []) (DhcpRfcCheck.sl []) (DhcpRfcCheck.sl [])
      0#usize rfl).1
    obtain ⟨rd, hrd, -, -⟩ := hconf
    exact DhcpRfcCheck.decode_nil_ne_ok rd (by simpa using hrd))
  (pin := 16656121321316167863)

#rfc_acceptance DhcpRfc.reply_order_rfc
  (witness := by
    obtain ⟨opts', len, out', hord, henc⟩ := DhcpRfcCheck.reply_order_witness
    exact ⟨DhcpRfcCheck.replySend, DhcpRfcCheck.replyFixed, DhcpRfcCheck.sl [], DhcpRfcCheck.sl [],
      DhcpRfcCheck.sl [], DhcpRfcCheck.replyOpts, opts', DhcpRfcCheck.replyVals,
      DhcpRfcCheck.out300, out', len, rfl, hord, henc, DhcpRfcCheck.replySend_prl,
      DhcpRfcCheck.replySend_size, trivial⟩)
  (mutant dhcp.order_reply_options := fun _ opts => ok opts)
  (refutes := by
    intro h
    obtain ⟨len, out', henc⟩ := DhcpRfcCheck.reply_direct_witness
    have hsbm := (h DhcpRfcCheck.replySend DhcpRfcCheck.replyFixed (DhcpRfcCheck.sl [])
      (DhcpRfcCheck.sl []) (DhcpRfcCheck.sl []) DhcpRfcCheck.replyOpts DhcpRfcCheck.replyOpts
      DhcpRfcCheck.replyVals DhcpRfcCheck.out300 out' len rfl rfl henc
      DhcpRfcCheck.replySend_prl DhcpRfcCheck.replySend_size).2.2.1
    exact DhcpRfcCheck.reply_unordered_bad len out' henc hsbm)
  (pin := 10962495038088094827)

/- Part 1, the wire format, is covered across decoding, encoding, reply
option ordering, and option value validation: the decoder and encoder
contracts, payload decoding and encoding, trailing-pad and trailing-NUL
checks, splitting recommendations, datagram sizing, parameter request list
ordering, and RFC 2132 option length and value decoding. Parts 2 and 3
(what each client or server message must carry, and where it goes) are
rules on the messages an engine builds, which live in `crates/engines/dhcp`. -/
#rfc_coverage (spec := DhcpProtoSpec)
  Dhcp.DecoderCorrect => DhcpRfc.decoder_rfc
  Dhcp.Violates => DhcpRfc.decoder_rfc
  Dhcp.lenOk => DhcpRfc.decoder_rfc
  Dhcp.ExtraInsts => DhcpRfc.decoder_rfc
  Dhcp.scanOverloaded => DhcpRfc.decoder_rfc
  Dhcp.textField => DhcpRfc.decoder_rfc
  Dhcp.OverloadIs => DhcpRfc.decode_rfc
  Dhcp.overloadOf => DhcpRfc.decode_rfc
  Dhcp.Message.msgType => DhcpRfc.decode_rfc
  Dhcp.Conforms => DhcpRfc.conforms_rfc
  Dhcp.decode => DhcpRfc.decode_rfc
  Dhcp.scan => DhcpRfc.scan_rfc
  Dhcp.collect => DhcpRfc.scan_rfc
  Dhcp.MessageType.ofCode => DhcpRfc.message_type_rfc
  Dhcp.MessageType.fromClient => DhcpRfc.from_client_rfc
  Dhcp.usesFile => DhcpRfc.overload_rfc
  Dhcp.usesSname => DhcpRfc.overload_rfc
  Dhcp.Kind.decode => DhcpRfc.option_valid_rfc
  Dhcp.Kind.lengthOk => DhcpRfc.option_length_ok_rfc
  Dhcp.EncoderCorrect => DhcpRfc.encoder_rfc
  Dhcp.EncodingShould => DhcpRfc.encode_rfc
  Dhcp.EncodeOk => DhcpRfc.encode_rfc
  Dhcp.ReplyOk => DhcpRfc.reply_order_rfc
  Dhcp.PadsAfterEnd => DhcpRfc.encode_rfc
  Dhcp.TextNulFree => DhcpRfc.text_nul_free_rfc
  Dhcp.Whole => DhcpRfc.encode_rfc
  Dhcp.SplitsOnlyForced => DhcpRfc.encode_rfc
  Dhcp.InRequestedOrder => DhcpRfc.reply_order_rfc
  Dhcp.ServerOrderMust => DhcpRfc.reply_order_rfc
  Dhcp.ServerBytesMust => DhcpRfc.reply_order_rfc
  Dhcp.DatagramSizeOk => DhcpRfc.encode_rfc
  -- Not codec rules. Each one below constrains which header values and which
  -- options a client or server chooses to put in a message, given its role,
  -- its configuration or its earlier messages. The codec has no such inputs:
  -- `encode_message` writes the `Fixed` header, the `OptionEntry` list and the
  -- values its caller gives it (its contract is `Dhcp.EncoderCorrect` and
  -- `Dhcp.EncodeOk` above), so these rules hold or fail in the caller, the
  -- DHCP engine in `crates/engines/dhcp`.
  -- Client messages, built by `Client::message` in `crates/engines/dhcp/src/lib.rs`:
  -- covered in `crates/engines/dhcp/verification/acceptance/EngineDhcpAcceptance.lean` by
  -- `DhcpEngineRfc.client_message_must_rfc`.
  Dhcp.ClientSendMust => not covered
  -- Same builder; engine theorem `DhcpEngineRfc.client_message_should_rfc`.
  Dhcp.ClientSendShould => not covered
  -- Same builder; engine theorem `DhcpEngineRfc.client_message_should_rfc`.
  Dhcp.VendorClassShould => not covered
  -- Same builder; engine theorem `DhcpEngineRfc.client_message_dest_rfc`.
  Dhcp.ClientDestOk => not covered
  -- The client identifier comes from `ClientConfig` (`crates/engines/dhcp/src/lib.rs`);
  -- not covered in `crates/engines/dhcp` either.
  Dhcp.ClientIdTypeShould => not covered
  -- A rule across every message one client sends (a client run in
  -- `crates/engines/dhcp/src/lib.rs`); not covered in `crates/engines/dhcp` either.
  Dhcp.ClientSessionMust => not covered
  -- Server replies: what the server engine sends, not the codec. Engine
  -- theorem `DhcpEngineRfc.server_meets_rfc_rfc` (every run of the server
  -- from `Server::new`, every configuration, meets `Dhcp.ServerRunOk`, which
  -- holds every reply to `ServerReplyOk`).
  Dhcp.ReplyDestOk => not covered
  Dhcp.ServerSendMust => not covered
  Dhcp.ServerTimesMust => not covered
  Dhcp.ServerAddressMust => not covered
  Dhcp.ServerParamsMust => not covered
  -- The SHOULDs on a reply's content (message option, no 'yiaddr' to a
  -- DHCPINFORM, agreement with the offer, T1 and T2 present); not covered in
  -- `crates/engines/dhcp` either.
  Dhcp.ServerSendShould => not covered
  -- The order of the address lists and static routes a server returns:
  -- engine theorem `DhcpEngineRfc.server_shoulds_rfc` (every reply of every
  -- run of the server keeps the order of the values the RFC 2131 section
  -- 4.3.1 rules select for the client).
  Dhcp.PreferenceOrderShould => not covered
  Dhcp.StaticRouteOrderShould => not covered
  -- Vendor information only in option 43, and its encapsulation: engine
  -- theorem `DhcpEngineRfc.server_vendor_rfc` (every reply of every run of
  -- the server from `Server::new`, every configuration). The codec's part is
  -- `DhcpRfc.encapsulated_rfc` and `DhcpRfc.option_defined_rfc` above.
  Dhcp.VendorReplyShould => not covered
  Dhcp.VendorEncapsulationShould => not covered
  -- Helpers of the engine rules above: `FieldContent.altOf` is used only by
  -- `ServerParamsMust` (covered in `crates/engines/dhcp` through
  -- `server_meets_rfc_rfc`); `Req.mustHold` and `Req.shouldHold` only by
  -- `ClientSendMust`, `ClientSendShould`, `ServerSendMust` and
  -- `ServerSendShould`.
  Dhcp.FieldContent.altOf => not covered
  Dhcp.Req.mustHold => not covered
  Dhcp.Req.shouldHold => not covered
