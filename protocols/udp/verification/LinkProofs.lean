import FictionetProtoIp
import FictionetProtoMptcp
import FictionetProtoTcp
import FictionetProtoUdp

open Aeneas Aeneas.Std Result fictionet_proto_ip fictionet_proto_mptcp fictionet_proto_tcp fictionet_proto_udp

namespace LinkProofs

private theorem result_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (spec : m ⦃ p ⦄) : ∃ value, m = ok value ∧ p value := by
  cases m <;> simp_all

private theorem total_if {α : Type} (c : Prop) [Decidable c] (a b : Result α)
    (ha : ∃ value, a = ok value) (hb : ∃ value, b = ok value) :
    ∃ value, (if c then a else b) = ok value := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha
  · simpa only [ite_eq_right h] using hb

private theorem total_bind {α β : Type} (m : Result α) (next : α → Result β)
    (hm : ∃ value, m = ok value) (hn : ∀ value, ∃ result, next value = ok result) :
    ∃ result, Std.bind m next = ok result := by
  obtain ⟨value, call⟩ := hm
  rw [call, bind_ok]
  exact hn value

/-- The ICMP code classifier returns a protocol result for every input. -/
theorem icmp_code_total (family : icmp.Family) (kind code : U8) :
    ∃ result, icmp.check_code family kind code = ok result := by
  cases family <;> unfold icmp.check_code
  all_goals repeat' split
  all_goals exact ⟨_, rfl⟩

/-- RFC 4443 section 3.2: receivers ignore every Packet Too Big code. -/
theorem icmp_packet_too_big_code (code : U8) :
    icmp.check_code .V6 2#u8 code = ok (.Ok ()) := by
  rfl

/-- RFC 4443 sections 4.1 and 4.2: Echo codes are zero. -/
theorem icmp_echo_code (kind code : U8) (echo : kind = 128#u8 ∨ kind = 129#u8) :
    icmp.check_code .V6 kind code =
      ok (if code.val = 0 then .Ok () else .Err .Code) := by
  rcases echo with rfl | rfl
  all_goals change (if code ≤ 0#u8 then ok (core.result.Result.Ok () : core.result.Result Unit icmp.Error) else ok (.Err .Code)) = _
  all_goals split <;> simp_all

/-- RFC 4443 section 3.1: Destination Unreachable carries codes zero through six. -/
theorem icmp_destination_code (code : U8) :
    icmp.check_code .V6 1#u8 code =
      ok (if code.val ≤ 6 then .Ok () else .Err .Code) := by
  change (if code ≤ 6#u8 then ok (core.result.Result.Ok () : core.result.Result Unit icmp.Error) else ok (.Err .Code)) = _
  split <;> simp_all

/-- RFC 4443 section 3.3: Time Exceeded carries codes zero and one. -/
theorem icmp_time_code (code : U8) :
    icmp.check_code .V6 3#u8 code =
      ok (if code.val ≤ 1 then .Ok () else .Err .Code) := by
  change (if code ≤ 1#u8 then ok (core.result.Result.Ok () : core.result.Result Unit icmp.Error) else ok (.Err .Code)) = _
  split <;> simp_all

/-- RFC 4443 section 3.4: Parameter Problem carries codes zero through two. -/
theorem icmp_parameter_code (code : U8) :
    icmp.check_code .V6 4#u8 code =
      ok (if code.val ≤ 2 then .Ok () else .Err .Code) := by
  change (if code ≤ 2#u8 then ok (core.result.Result.Ok () : core.result.Result Unit icmp.Error) else ok (.Err .Code)) = _
  split <;> simp_all

/-- Each UDP byte transition returns a protocol result in every state. -/
theorem udp_byte_total (state : udp.ReadHeader) (byte : U8) :
    ∃ result, udp.ReadHeader.byte state byte = ok result := by
  obtain ⟨source, hs, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.source 8#i32 (by simp) (by simp))
  obtain ⟨destination, hd, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.destination 8#i32 (by simp) (by simp))
  obtain ⟨length, hl, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.payload_length 8#i32 (by simp) (by simp))
  obtain ⟨checksum, hc, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.checksum 8#i32 (by simp) (by simp))
  unfold udp.ReadHeader.byte
  simp only [hs, hd, hl, hc, lift, bind_ok]
  cases ha : U8.checked_add state.at 1#u8
  all_goals simp only [bind_tc_eq, bind_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  all_goals repeat' first | apply total_if | exact ⟨_, rfl⟩ | split
  all_goals simp only [bind_ok]
  all_goals exact ⟨_, rfl⟩

/-- Each fixed TCP header transition returns a protocol result in every state. -/
theorem tcp_fixed_total (state : tcp.HeaderParser) (byte : U8) :
    ∃ result, tcp.HeaderParser.fixed state byte = ok result := by
  obtain ⟨source, hs, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.source 8#i32 (by simp) (by simp))
  obtain ⟨destination, hd, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.destination 8#i32 (by simp) (by simp))
  obtain ⟨sequence, hq, _⟩ := result_of_spec
    (U32.ShiftLeft_IScalar_spec state.value.sequence 8#i32 (by simp) (by simp))
  obtain ⟨acknowledgment, ha, _⟩ := result_of_spec
    (U32.ShiftLeft_IScalar_spec state.value.acknowledgment 8#i32 (by simp) (by simp))
  obtain ⟨window, hw, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.window 8#i32 (by simp) (by simp))
  obtain ⟨checksum, hc, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.checksum 8#i32 (by simp) (by simp))
  obtain ⟨urgent, hu, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.value.urgent_pointer 8#i32 (by simp) (by simp))
  obtain ⟨words, ho, _⟩ := result_of_spec
    (U8.ShiftRight_IScalar_spec byte 4#i32 (by simp) (by simp))
  unfold tcp.HeaderParser.fixed
  simp only [hs, hd, hq, ha, hw, hc, hu, ho, lift, bind_ok,
        core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  repeat' first | apply total_if | exact ⟨_, rfl⟩ | split
  all_goals simp only [bind_tc_eq, bind_ok]
  all_goals exact ⟨_, rfl⟩

private def bytesSource : fictionet_core.Source (List U8) U8 where
  ready := fictionet_core.Source.ready.default U8
  skip := fictionet_core.Source.skip.default U8
  next bytes := ok (bytes.head?, bytes.tail)

/-- A finite byte source makes the real UDP step loop return in every state. -/
theorem udp_loop_total (state : udp.ReadHeader) (bytes : List U8) (did : Bool) :
    ∃ result, udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop
      bytesSource state bytes did = ok result := by
  induction bytes generalizing state did with
  | nil =>
    rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases state with
    | mk value cursor done out => cases done <;> simp [bytesSource]
  | cons byte rest ih =>
    rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : state.done
    · simp only [Bool.false_eq_true, ite_false, bytesSource,
        List.head?_cons, List.tail_cons, bind_ok]
      simp only [uncurry]
      obtain ⟨⟨result, after⟩, call⟩ := udp_byte_total state byte
      rw [call]
      simp only [bind_ok, uncurry]
      cases result with
      | Ok => exact ih after true
      | Err error => exact ih { after with done := true, out := some (.Err error) } true
    · simp only [ite_true]
      exact ⟨_, rfl⟩

private def udpResume (second : List U8) :
    udp.Header × U8 × Bool × Option (core.result.Result (fictionet_codec.parse.Fed udp.Header) udp.Error) × List U8 × Bool →
    Result (udp.Header × U8 × Bool × Option (core.result.Result (fictionet_codec.parse.Fed udp.Header) udp.Error) × List U8 × Bool)
  | (header, cursor, done, out, left, did) =>
    if done then ok (header, cursor, done, out, left ++ second, did)
    else udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop
      bytesSource ⟨header, cursor, done, out⟩ second did

/-- RFC 768 header fields, output and unread payload are unchanged by any cut. -/
theorem udp_split (state : udp.ReadHeader) (first second : List U8) (did : Bool) :
    udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state (first ++ second) did =
      Std.bind (udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state first did)
        (udpResume second) := by
  induction first generalizing state did with
  | nil =>
    conv_rhs => arg 1; rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases state with
    | mk value cursor done out =>
      cases done <;> simp [bytesSource, udpResume]
      rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      rfl
  | cons byte rest ih =>
    conv_lhs => rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    conv_rhs => arg 1; rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : state.done
    · simp only [Bool.false_eq_true, ite_false, bytesSource,
        List.head?_cons, List.tail_cons, List.cons_append, bind_ok]
      simp only [uncurry]
      obtain ⟨⟨result, after⟩, call⟩ := udp_byte_total state byte
      rw [call]
      simp only [bind_ok, uncurry]
      cases result with
      | Ok => exact ih after true
      | Err error => exact ih { after with done := true, out := some (.Err error) } true
    · simp [udpResume]

private theorem shift16_eight (value : U16) :
    value <<< 8#i32 = ok (⟨value.bv <<< 8⟩ : U16) := by rfl

/-- RFC 4302 section 2.2: an Authentication Header cannot have zero payload length. -/
theorem authentication_minimum (state : ip.ReadExtension)
    (cursor : state.at = 1#usize) (kind : state.kind = .Authentication) :
    ip.ReadExtension.byte state 0#u8 = ok (.Err .Length, state) := by
  simp only [ip.ReadExtension.byte, cursor, kind]
  rfl

/-- RFC 8200 section 4.5: the Fragment reserved octet does not affect its length. -/
theorem fragment_reserved_octet (state : ip.ReadExtension) (byte : U8)
    (cursor : state.at = 1#usize) (kind : state.kind = .Fragment) :
    ip.ReadExtension.byte state byte =
      ok (.Ok (), { state with «at» := 2#usize, length := 8#usize }) := by
  have increment : Usize.checked_add 1#usize 1#usize = some 2#usize := by
    have spec := Usize.checked_add_bv_spec 1#usize 1#usize
    cases call : Usize.checked_add 1#usize 1#usize with
    | none => simp only [call] at spec; scalar_tac
    | some value =>
      simp only [call] at spec
      have equal : value = 2#usize := by scalar_tac
      subst value
      rfl
  simp [ip.ReadExtension.byte, cursor, kind, increment,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    lift, bind_ok]

/-- RFC 9293 section 3.1: a Data Offset below five words is rejected. -/
theorem tcp_short_header (state : tcp.HeaderParser) (byte : U8)
    (cursor : state.at = 12#usize) (short : byte.val / 16 < 5) :
    tcp.HeaderParser.fixed state byte = ok (.Err .Length, state) := by
  obtain ⟨words, call, value, _⟩ := result_of_spec
    (U8.ShiftRight_IScalar_spec byte 4#i32 (by simp) (by simp))
  have too_short : words < 5#u8 := by
    simp only [Nat.shiftRight_eq_div_pow] at value
    scalar_tac
  simp only [tcp.HeaderParser.fixed, cursor, call, bind_ok]
  change (if words < 5#u8 then ok (core.result.Result.Err tcp.Error.Length, state) else _) = _
  simp only [too_short, ite_true]

/-- RFC 8684 section 3.3.8: MP_PRIO has three octets and preserves the backup bit. -/
theorem mptcp_priority (state : mptcp.Parser) (flags : U8)
    (subtype : state.prefix.val / 16 = 5) (length : state.length = 3#u8) :
    mptcp.Parser.start state flags =
      ok (.Ok (), { state with value := .Prio (state.prefix &&& 1#u8 != 0#u8) }) := by
  obtain ⟨tag, call, value, _⟩ := result_of_spec
    (U8.ShiftRight_IScalar_spec state.prefix 4#i32 (by simp) (by simp))
  have equal : tag = 5#u8 := by
    simp only [Nat.shiftRight_eq_div_pow] at value
    scalar_tac
  subst tag
  simp only [mptcp.Parser.start, call, lift, bind_ok]
  change (match state.length with
    | 3#uscalar => ok (core.result.Result.Ok (),
        { state with value := .Prio (state.prefix &&& mptcp.LOW_FLAG != 0#u8) })
    | _ => ok (core.result.Result.Err mptcp.Error.Length, state)) = _
  rw [length]
  simp only [mptcp.LOW_FLAG]
  rfl

/-- RFC 8684 section 3.3.8: other MP_PRIO lengths are rejected. -/
theorem mptcp_priority_length (state : mptcp.Parser) (flags : U8)
    (subtype : state.prefix.val / 16 = 5) (length : state.length ≠ 3#u8) :
    mptcp.Parser.start state flags = ok (.Err .Length, state) := by
  obtain ⟨tag, call, value, _⟩ := result_of_spec
    (U8.ShiftRight_IScalar_spec state.prefix 4#i32 (by simp) (by simp))
  have equal : tag = 5#u8 := by
    simp only [Nat.shiftRight_eq_div_pow] at value
    scalar_tac
  subst tag
  simp only [mptcp.Parser.start, call, lift, bind_ok]
  change (match state.length with
    | 3#uscalar => ok (core.result.Result.Ok (),
        { state with value := .Prio (state.prefix &&& mptcp.LOW_FLAG != 0#u8) })
    | _ => ok (core.result.Result.Err mptcp.Error.Length, state)) = _
  split
  · contradiction
  · rfl

/-- RFC 768, Fields: a UDP length smaller than the eight-octet header is rejected. -/
theorem udp_short_length (state : udp.ReadHeader) (byte : U8)
    (cursor : state.at = 7#u8) (short : state.value.payload_length.val < 8) :
    ∃ after, udp.ReadHeader.byte state byte = ok (.Err .Length, after) := by
  have increment : U8.checked_add 7#u8 1#u8 = some 8#u8 := by
    have spec := U8.checked_add_bv_spec 7#u8 1#u8
    cases call : U8.checked_add 7#u8 1#u8 with
    | none => simp only [call] at spec; scalar_tac
    | some value =>
      simp only [call] at spec
      have equal : value = 8#u8 := by scalar_tac
      subst value
      rfl
  have subtract : U16.checked_sub state.value.payload_length 8#u16 = none := by
    have spec := U16.checked_sub_bv_spec state.value.payload_length 8#u16
    cases call : U16.checked_sub state.value.payload_length 8#u16 with
    | none => rfl
    | some value => simp only [call] at spec; scalar_tac
  have width : core.convert.num.FromUsizeU8.from 8#u8 = 8#usize := by scalar_tac
  simp [udp.ReadHeader.byte, cursor, shift16_eight, increment, subtract,
    width, udp.HEADER_LEN, lift, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- RFC 768, Fields: every encodable UDP length is accepted and excludes the header. -/
theorem udp_valid_length (state : udp.ReadHeader) (byte : U8)
    (cursor : state.at = 7#u8) (valid : 8 ≤ state.value.payload_length.val) :
    ∃ after, udp.ReadHeader.byte state byte = ok (.Ok (), after) ∧
      after.done = true ∧ after.value.payload_length.val + 8 = state.value.payload_length.val := by
  have increment : U8.checked_add 7#u8 1#u8 = some 8#u8 := by
    have spec := U8.checked_add_bv_spec 7#u8 1#u8
    cases call : U8.checked_add 7#u8 1#u8 with
    | none => simp only [call] at spec; scalar_tac
    | some value =>
      simp only [call] at spec
      have equal : value = 8#u8 := by scalar_tac
      subst value
      rfl
  have width : core.convert.num.FromUsizeU8.from 8#u8 = 8#usize := by scalar_tac
  have spec := U16.checked_sub_bv_spec state.value.payload_length 8#u16
  cases subtract : U16.checked_sub state.value.payload_length 8#u16 with
  | none => simp only [subtract] at spec; scalar_tac
  | some payload =>
    simp only [subtract] at spec
    have payload_length : payload.val + 8 = state.value.payload_length.val := by scalar_tac
    simp [udp.ReadHeader.byte, cursor, shift16_eight, increment, subtract,
      width, udp.HEADER_LEN, lift, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, payload_length]

private def extensionResume (second : List U8)
    (result : ip.ExtensionKind × icmp.Family × ip.Extension × Usize × Usize × Usize × Bool × Bool ×
      Option (core.result.Result (fictionet_codec.parse.Fed ip.Extension) ip.Error) × List U8 × Bool) :=
  match result with
  | (kind, family, value, cursor, length, left, option_length, done, out, rest, did) =>
    if done then ok (kind, family, value, cursor, length, left, option_length, done, out, rest ++ second, did)
    else ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop bytesSource
      ⟨kind, family, value, cursor, length, left, option_length, done, out⟩ second did

/-- RFC 8200 sections 4.2 through 4.5 and RFC 4302 section 2:
extension values, spans, output and unread payload are unchanged by any cut. -/
theorem extension_split (state : ip.ReadExtension) (first second : List U8) (did : Bool) :
    ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop bytesSource state (first ++ second) did =
      Std.bind (ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop bytesSource state first did)
        (extensionResume second) := by
  induction first generalizing state did with
  | nil =>
    conv_rhs => arg 1; rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
    cases state with
    | mk kind family value cursor length left option_length done out =>
      cases done <;> simp [bytesSource, extensionResume]
      rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
      rfl
  | cons byte rest ih =>
    conv_lhs => rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
    conv_rhs => arg 1; rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : state.done
    · simp only [Bool.false_eq_true, ite_false, bytesSource,
        List.head?_cons, List.tail_cons, List.cons_append, bind_ok, uncurry]
      rw [Std.bind_assoc]
      congr 1
      funext ⟨result, after⟩
      cases result with
      | Ok => exact ih after true
      | Err error => exact ih { after with done := true, out := some (.Err error) } true
    · simp [extensionResume]

private def icmpResume (second : List U8)
    (result : icmp.Family × U8 × U8 × U16 × U32 × U32 × U32 × U32 × U8 × U8 × Bool ×
      Option (core.result.Result (fictionet_codec.parse.Fed icmp.Header) icmp.Error) × List U8 × Bool) :=
  match result with
  | (family, kind, code, checksum, word, originate, receive, transmit, cursor, length, done, out, rest, did) =>
    if done then ok (family, kind, code, checksum, word, originate, receive, transmit,
      cursor, length, done, out, rest ++ second, did)
    else icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource
      ⟨family, kind, code, checksum, word, originate, receive, transmit, cursor, length, done, out⟩ second did

/-- RFC 792 message formats and RFC 4443 sections 3 and 4:
ICMP fields, output and unread payload are unchanged by any cut. -/
theorem icmp_split (state : icmp.ReadHeader) (first second : List U8) (did : Bool) :
    icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state (first ++ second) did =
      Std.bind (icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state first did)
        (icmpResume second) := by
  induction first generalizing state did with
  | nil =>
    conv_rhs => arg 1; rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases state with
    | mk family kind code checksum word originate receive transmit cursor length done out =>
      cases done <;> simp [bytesSource, icmpResume]
      rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      rfl
  | cons byte rest ih =>
    conv_lhs => rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    conv_rhs => arg 1; rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : state.done
    · simp only [Bool.false_eq_true, ite_false, bytesSource,
        List.head?_cons, List.tail_cons, List.cons_append, bind_ok, uncurry]
      rw [Std.bind_assoc]
      congr 1
      funext ⟨result, after⟩
      cases result with
      | Ok => exact ih after true
      | Err error => exact ih { after with done := true, out := some (.Err error) } true
    · simp [icmpResume]

set_option maxHeartbeats 2000000 in
/-- Every ICMP byte transition returns a protocol result, even outside reachable states. -/
theorem icmp_byte_total (state : icmp.ReadHeader) (byte : U8) :
    ∃ result, icmp.ReadHeader.byte state byte = ok result := by
  obtain ⟨checksum, hc, _⟩ := result_of_spec
    (U16.ShiftLeft_IScalar_spec state.checksum 8#i32 (by simp) (by simp))
  obtain ⟨word, hw, _⟩ := result_of_spec
    (U32.ShiftLeft_IScalar_spec state.word 8#i32 (by simp) (by simp))
  obtain ⟨originate, ho, _⟩ := result_of_spec
    (U32.ShiftLeft_IScalar_spec state.originate 8#i32 (by simp) (by simp))
  obtain ⟨receive, hr, _⟩ := result_of_spec
    (U32.ShiftLeft_IScalar_spec state.receive 8#i32 (by simp) (by simp))
  obtain ⟨transmit, ht, _⟩ := result_of_spec
    (U32.ShiftLeft_IScalar_spec state.transmit 8#i32 (by simp) (by simp))
  obtain ⟨high, hh, _⟩ := result_of_spec
    (U32.ShiftRight_IScalar_spec state.word 16#i32 (by simp) (by simp))
  obtain ⟨pointer, hp, _⟩ := result_of_spec
    (U32.ShiftRight_IScalar_spec state.word 24#i32 (by simp) (by simp))
  obtain ⟨kind_result, hk⟩ := icmp_code_total state.family byte 0#u8
  obtain ⟨code_result, hd⟩ := icmp_code_total state.family state.kind byte
  have family_total : ∃ result,
      icmp.Family.Insts.CoreCmpPartialEqFamily.eq state.family .V4 = ok result := by
    cases state.family <;> simp [icmp.Family.Insts.CoreCmpPartialEqFamily.eq]
  obtain ⟨family_equal, hf⟩ := family_total
  unfold icmp.ReadHeader.byte
  simp only [hc, hw, ho, hr, ht, hh, hp, hk, hd, hf, lift, bind_ok]
  cases increment : U8.checked_add state.have 1#u8
  all_goals simp only [bind_tc_eq, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  all_goals repeat' first | apply total_if | exact ⟨_, rfl⟩ | split
  all_goals
    repeat' first | exact ⟨_, rfl⟩ | apply total_if | apply total_bind | intro value | split
  all_goals cases ‹Never›

private def countedByte : fictionet_core.Source (Option U8 × Nat) U8 where
  ready := fictionet_core.Source.ready.default U8
  skip := fictionet_core.Source.skip.default U8
  next input := ok (input.1, (none, input.2 + 1))

/-- One byte of UDP input needs at most two source polls, including the empty poll. -/
theorem udp_byte_work (state : udp.ReadHeader) (byte : U8) (now : fictionet_core.Time) :
    ∃ wake after input,
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step countedByte state now (some byte, 0) =
        ok (wake, after, input) ∧ input.2 ≤ 2 := by
  unfold udp.ReadHeader.Insts.Fictionet_coreSMU8.step
  rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
  cases hd : state.done
  · simp only [Bool.false_eq_true, ite_false, countedByte, bind_ok, uncurry]
    obtain ⟨⟨result, after⟩, call⟩ := udp_byte_total state byte
    rw [call]
    simp only [bind_ok, uncurry]
    cases result with
    | Ok =>
      simp only
      rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      cases after.done with
      | false => simp [uncurry]
      | true => simp [uncurry]
    | Err error =>
      simp only
      rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      simp [uncurry]
  · simp

/-- One byte of ICMP input needs at most two source polls, including the empty poll. -/
theorem icmp_byte_work (state : icmp.ReadHeader) (byte : U8) (now : fictionet_core.Time) :
    ∃ wake after input,
      icmp.ReadHeader.Insts.Fictionet_coreSMU8.step countedByte state now (some byte, 0) =
        ok (wake, after, input) ∧ input.2 ≤ 2 := by
  unfold icmp.ReadHeader.Insts.Fictionet_coreSMU8.step
  rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
  cases hd : state.done
  · simp only [Bool.false_eq_true, ite_false, countedByte, bind_ok, uncurry]
    obtain ⟨⟨result, after⟩, call⟩ := icmp_byte_total state byte
    rw [call]
    simp only [bind_ok, uncurry]
    cases result with
    | Ok =>
      simp only
      rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      cases after.done with
      | false => simp [uncurry]
      | true => simp [uncurry]
    | Err error =>
      simp only
      rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      simp [uncurry]
  · simp

private theorem shift32_eight (value : U32) :
    value <<< 8#i32 = ok (⟨value.bv <<< 8⟩ : U32) := by rfl

private theorem shift16_three (value : U16) :
    value >>> 3#i32 = ok (⟨value.bv >>> 3⟩ : U16) := by rfl

set_option maxHeartbeats 2000000 in
/-- Every extension byte transition returns a protocol result in every state. -/
theorem extension_byte_total (state : ip.ReadExtension) (byte : U8) :
    ∃ result, ip.ReadExtension.byte state byte = ok result := by
  unfold ip.ReadExtension.byte
  simp only [shift16_eight, shift32_eight, shift16_three, lift, bind_ok,
    core.option.Option.ok_or, core.option.Option.and_then,
    ip.ReadExtension.byte.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    ip.ReadExtension.byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    ip.ReadExtension.byte.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  repeat' first | exact ⟨_, rfl⟩ | apply total_if | apply total_bind | intro value | split
  all_goals cases ‹Never›

private theorem join16 (value : BitVec 16) :
    ((BitVec.setWidth 16 (BitVec.setWidth 8 (value >>> 8)) <<< 8) |||
      BitVec.setWidth 16 (BitVec.setWidth 8 value)) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  by_cases low : index < 8
  · simp [BitVec.getLsbD_setWidth, bound, low]
  · have high : index - 8 < 8 := by omega
    have back : 8 + (index - 8) = index := by omega
    simp [BitVec.getLsbD_setWidth, bound, low, high, back]

private theorem checked_increment (value : U8) (small : value.val < 255) :
    U8.checked_add value 1#u8 = some (⟨(value.bv + 1#8 : BitVec 8)⟩ : U8) := by
  have spec := U8.checked_add_bv_spec value 1#u8
  cases call : U8.checked_add value 1#u8 with
  | none => simp only [call] at spec; scalar_tac
  | some result =>
    simp only [call] at spec
    have equal : result = (⟨(value.bv + 1#8 : BitVec 8)⟩ : U8) := by
      apply U8.bv_eq_imp_eq
      exact spec.2.2
    subst result
    rfl

private theorem or_zero (value : U16) : (⟨0#16⟩ : U16) ||| value = value := by
  apply U16.bv_eq_imp_eq
  change 0#16 ||| value.bv = value.bv
  simp

private theorem join_scalar16 (value : U16) :
    (⟨BitVec.setWidth 16 (BitVec.setWidth 8 (value.bv >>> 8)) <<< 8⟩ : U16) |||
      (⟨BitVec.setWidth 16 (BitVec.setWidth 8 value.bv)⟩ : U16) = value := by
  apply U16.bv_eq_imp_eq
  exact join16 value.bv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- RFC 768, Fields: the encoder's eight stored octets reconstruct every encodable header. -/
theorem udp_buffer_round_trip (header : udp.Header) (fits : header.payload_length.val ≤ 65527) :
    ∃ encoded initial,
      udp.Header.emitter header = ok (.Ok encoded) ∧
      udp.Header.parser = ok initial ∧
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource initial encoded.bytes.val false =
        ok (header, 8#u8, true, some (.Ok (.Last header)), [], true) := by
  have length_spec := U16.checked_add_bv_spec header.payload_length 8#u16
  cases length_call : U16.checked_add header.payload_length 8#u16 with
  | none => simp only [length_call] at length_spec; scalar_tac
  | some length =>
    simp only [length_call] at length_spec
    have modulo_byte (value : Nat) (small : value < 256) :
        value % 2 ^ System.Platform.numBits = value := by
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with platform | platform <;> simp [platform] <;> omega
    have payload_back : U16.checked_sub length 8#u16 = some header.payload_length := by
      have spec := U16.checked_sub_bv_spec length 8#u16
      cases call : U16.checked_sub length 8#u16 with
      | none => simp only [call] at spec; scalar_tac
      | some payload =>
        simp only [call] at spec
        have equal : payload = header.payload_length := by scalar_tac
        subst payload
        rfl
    simp only [udp.Header.emitter, length_call, lift, bind_ok,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      fictionet_codec.emit.PutArray.new, udp.Header.parser]
    simp [Array.index_usize, core.num.U16.to_be_bytes, BitVec.toBEBytes,
      BitVec.toLEBytes.eq_def, bind_ok]
    repeat'
      rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      simp [bytesSource, udp.ReadHeader.byte, shift16_eight, lift, bind_ok, uncurry,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        checked_increment, core.convert.num.FromU16U8.from, or_zero,
        UScalar.eq_equiv, UScalar.val, -UScalar.bv_toNat,
        -U8.bv_toNat, -U16.bv_toNat, -Usize.bv_toNat,
        udp.HEADER_LEN, modulo_byte, join_scalar16, payload_back]

/-- One extension byte needs at most two source polls, including the empty poll. -/
theorem extension_byte_work (state : ip.ReadExtension) (byte : U8) (now : fictionet_core.Time) :
    ∃ wake after input,
      ip.ReadExtension.Insts.Fictionet_coreSMU8.step countedByte state now (some byte, 0) =
        ok (wake, after, input) ∧ input.2 ≤ 2 := by
  unfold ip.ReadExtension.Insts.Fictionet_coreSMU8.step
  rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
  cases hd : state.done
  · simp only [Bool.false_eq_true, ite_false, countedByte, bind_ok, uncurry]
    obtain ⟨⟨result, after⟩, call⟩ := extension_byte_total state byte
    rw [call]
    simp only [bind_ok, uncurry]
    cases result with
    | Ok =>
      simp only
      rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
      cases after.done with
      | false => simp [uncurry]
      | true => simp [uncurry]
    | Err error =>
      simp only
      rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
      simp [uncurry]
  · simp

/-- A finite byte source makes the real ICMP step loop return in every state. -/
theorem icmp_loop_total (state : icmp.ReadHeader) (bytes : List U8) (did : Bool) :
    ∃ result, icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop
      bytesSource state bytes did = ok result := by
  induction bytes generalizing state did with
  | nil =>
    rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases state with
    | mk family kind code checksum word originate receive transmit cursor length done out =>
      cases done <;> simp [bytesSource]
  | cons byte rest ih =>
    rw [icmp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : state.done
    · simp only [Bool.false_eq_true, ite_false, bytesSource,
        List.head?_cons, List.tail_cons, bind_ok, uncurry]
      obtain ⟨⟨result, after⟩, call⟩ := icmp_byte_total state byte
      rw [call]
      simp only [bind_ok, uncurry]
      cases result with
      | Ok => exact ih after true
      | Err error => exact ih { after with done := true, out := some (.Err error) } true
    · simp only [ite_true]
      exact ⟨_, rfl⟩

/-- A finite byte source makes the real extension step loop return in every state. -/
theorem extension_loop_total (state : ip.ReadExtension) (bytes : List U8) (did : Bool) :
    ∃ result, ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop
      bytesSource state bytes did = ok result := by
  induction bytes generalizing state did with
  | nil =>
    rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
    cases state with
    | mk kind family value cursor length left option_length done out =>
      cases done <;> simp [bytesSource]
  | cons byte rest ih =>
    rw [ip.ReadExtension.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : state.done
    · simp only [Bool.false_eq_true, ite_false, bytesSource,
        List.head?_cons, List.tail_cons, bind_ok, uncurry]
      obtain ⟨⟨result, after⟩, call⟩ := extension_byte_total state byte
      rw [call]
      simp only [bind_ok, uncurry]
      cases result with
      | Ok => exact ih after true
      | Err error => exact ih { after with done := true, out := some (.Err error) } true
    · simp only [ite_true]
      exact ⟨_, rfl⟩

/-- UDP output is taken once and leaves the rest of the parser state unchanged. -/
theorem udp_output_once (state : udp.ReadHeader) :
    udp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next state =
      ok (state.out, { state with out := none }) ∧
    udp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next { state with out := none } =
      ok (none, { state with out := none }) := by constructor <;> rfl

/-- ICMP output is taken once and leaves the rest of the parser state unchanged. -/
theorem icmp_output_once (state : icmp.ReadHeader) :
    icmp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next state =
      ok (state.out, { state with out := none }) ∧
    icmp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next { state with out := none } =
      ok (none, { state with out := none }) := by constructor <;> rfl

/-- Extension output is taken once and leaves values, spans and counters unchanged. -/
theorem extension_output_once (state : ip.ReadExtension) :
    ip.ReadExtension.Insts.Fictionet_coreSourceResultFedExtensionError.next state =
      ok (state.out, { state with out := none }) ∧
    ip.ReadExtension.Insts.Fictionet_coreSourceResultFedExtensionError.next { state with out := none } =
      ok (none, { state with out := none }) := by constructor <;> rfl

/-- Network byte order, RFC 768 Format. -/
private def network16 (high low : U8) : U16 :=
  ⟨(BitVec.setWidth 16 high.bv <<< 8) ||| BitVec.setWidth 16 low.bv⟩

private theorem network16_join (high low : U8) :
    (⟨BitVec.setWidth 16 high.bv <<< 8⟩ : U16) |||
      (⟨BitVec.setWidth 16 low.bv⟩ : U16) = network16 high low := by rfl

/-- Network byte order, RFC 4302 section 2. -/
private def network32 (a b c d : U8) : U32 :=
  ⟨(BitVec.setWidth 32 a.bv <<< 24) ||| (BitVec.setWidth 32 b.bv <<< 16) |||
    (BitVec.setWidth 32 c.bv <<< 8) ||| BitVec.setWidth 32 d.bv⟩

/-- RFC 4302 sections 2 and 2.2: three fixed words, with Payload Len
counting four-octet words minus two. IPv6 additionally requires eight-octet
alignment. The ICV algorithm and authentication are outside this grammar. -/
def authenticationLengthSpec (family : icmp.Family) (field : U8) :
    core.result.Result Nat ip.Error :=
  let length := (field.val + 2) * 4
  if length < 12 then .Err .Length
  else match family with
    | .V4 => .Ok length
    | .V6 => if length % 8 = 0 then .Ok length else .Err .Length

/-- RFC 4302 sections 2.1 through 2.6. Next Header, SPI and Sequence Number
are network-order values. Reserved octets are ignored on receipt. The ICV
is an opaque span after the twelve fixed octets, including alignment padding. -/
def authenticationSpec (family : icmp.Family) (bytes : List U8) :
    core.result.Result (Option ip.Extension) ip.Error × List U8 :=
  match bytes with
  | [] => (.Ok none, [])
  | [_] => (.Err .Cut, [])
  | next :: field :: body =>
    match authenticationLengthSpec family field with
    | .Err error => (.Err error, body)
    | .Ok length =>
      match body with
      | _ :: _ :: s0 :: s1 :: s2 :: s3 :: q0 :: q1 :: q2 :: q3 :: _ =>
        if bytes.length < length then (.Err .Cut, [])
        else (.Ok (some (.Authentication next (network32 s0 s1 s2 s3)
          (network32 q0 q1 q2 q3)
          ⟨12#usize, ⟨BitVec.ofNat System.Platform.numBits length⟩⟩)), bytes.drop length)
      | _ => (.Err .Cut, [])

/-- RFC 768 Format and Fields. The header has four network-order words;
Length includes its eight octets. Payload and its checksum are caller-owned.
An empty stream has no message; a nonempty proper prefix is truncated. -/
def udpSpec (bytes : List U8) :
    core.result.Result (Option udp.Header) udp.Error × List U8 :=
  match bytes with
  | s0 :: s1 :: d0 :: d1 :: l0 :: l1 :: c0 :: c1 :: rest =>
    let length := network16 l0 l1
    if length.val < 8 then (.Err .Length, rest)
    else (.Ok (some ⟨network16 s0 s1, network16 d0 d1,
      ⟨length.bv - 8#16⟩, network16 c0 c1⟩), rest)
  | [] => (.Ok none, [])
  | _ => (.Err .Cut, [])

private def udpObserve (state : udp.ReadHeader) (rest : List U8) :
    Result (core.result.Result (Option udp.Header) udp.Error × List U8) := do
  let (out, state) ← udp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next state
  match out with
  | some (.Err error) => ok (.Err error, rest)
  | some (.Ok (.Last header)) => ok (.Ok (some header), rest)
  | some (.Ok (.More header)) => ok (.Ok (some header), rest)
  | none =>
    let (ended, _) ← udp.ReadHeader.Insts.Fictionet_codecParseParseHeaderError.end state
    match ended with
    | .Err error => ok (.Err error, rest)
    | .Ok () => ok (.Ok none, rest)

/-- Observe the real translated state machine through step, next and end. -/
def udpRead (bytes : List U8) :
    Result (core.result.Result (Option udp.Header) udp.Error × List U8) := do
  let initial ← udp.Header.parser
  let (_, state, rest) ← udp.ReadHeader.Insts.Fictionet_coreSMU8.step
    bytesSource initial ⟨0#u64⟩ bytes
  udpObserve state rest

private theorem subtract_eight (value : U16) :
    U16.checked_sub value 8#u16 =
      if value.val < 8 then none else some (⟨value.bv - 8#16⟩ : U16) := by
  have spec := U16.checked_sub_bv_spec value 8#u16
  cases call : U16.checked_sub value 8#u16 with
  | none => simp only [call] at spec; split <;> scalar_tac
  | some result =>
    simp only [call] at spec
    have equal : result = (⟨value.bv - 8#16⟩ : U16) := by
      apply U16.bv_eq_imp_eq
      exact spec.2.2
    subst result
    split <;> scalar_tac

private theorem cursor_eight (value : U8) :
    (core.convert.num.FromUsizeU8.from value = 8#usize) = (value = 8#u8) := by
  apply propext
  constructor <;> intro equal <;> scalar_tac

private theorem byte_eq_val (a b : U8) : (a = b) = (a.val = b.val) := by
  apply propext
  constructor <;> intro equal <;> scalar_tac

private theorem byte_val (bits : BitVec 8) : (⟨bits⟩ : U8).val = bits.toNat := by rfl

/-- RFC 4302 section 2.2: every odd Payload Len would give an IPv6 AH
length congruent to four modulo eight, and is rejected by the real parser. -/
theorem authentication_ipv6_alignment (state : ip.ReadExtension) (field : U8)
    (cursor : state.at = 1#usize) (kind : state.kind = .Authentication)
    (family : state.family = .V6) (odd : field.val % 2 = 1) :
    ip.ReadExtension.byte state field = ok (.Err .Length, state) := by
  have nonzero : field ≠ 0#u8 := by intro equal; subst field; simp at odd
  simp [ip.ReadExtension.byte, cursor, kind, family, nonzero, odd, lift, bind_ok]
  cases state
  simp_all

#print axioms authentication_ipv6_alignment

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem udp_eight (s0 s1 d0 d1 l0 l1 c0 c1 : U8) (rest : List U8) :
    udpRead (s0 :: s1 :: d0 :: d1 :: l0 :: l1 :: c0 :: c1 :: rest) =
      ok (udpSpec (s0 :: s1 :: d0 :: d1 :: l0 :: l1 :: c0 :: c1 :: rest)) := by
  have subtract := subtract_eight (network16 l0 l1)
  by_cases short : (network16 l0 l1).val < 8
  all_goals
    simp only [short, ite_true, ite_false] at subtract
    unfold udpRead udpObserve udp.Header.parser udp.ReadHeader.Insts.Fictionet_coreSMU8.step
    simp only [bind_ok]
    repeat'
      rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      simp [bytesSource, udp.ReadHeader.byte, shift16_eight, checked_increment,
        lift, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, udp.HEADER_LEN,
        udp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next,
        core.option.Option.take,
        udp.ReadHeader.Insts.Fictionet_codecParseParseHeaderError.end,
        core.convert.num.FromU16U8.from, cursor_eight,
        udpSpec, or_zero, byte_eq_val, byte_val, network16_join, subtract, short]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Every byte sequence gives exactly the RFC header, length error or
truncation specified above, preserving all bytes after the header. -/
theorem udp_refines (bytes : List U8) : udpRead bytes = ok (udpSpec bytes) := by
  rcases bytes with _ | ⟨s0, _ | ⟨s1, _ | ⟨d0, _ | ⟨d1,
    _ | ⟨l0, _ | ⟨l1, _ | ⟨c0, _ | ⟨c1, rest⟩⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.cons.cons.cons =>
    exact udp_eight s0 s1 d0 d1 l0 l1 c0 c1 rest
  all_goals
    unfold udpRead udpObserve udp.Header.parser udp.ReadHeader.Insts.Fictionet_coreSMU8.step
    simp only [bind_ok]
    repeat'
      rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
      simp [bytesSource, udp.ReadHeader.byte, shift16_eight, checked_increment,
        lift, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, udp.HEADER_LEN,
        udp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next,
        core.option.Option.take,
        udp.ReadHeader.Insts.Fictionet_codecParseParseHeaderError.end,
        core.convert.num.FromU16U8.from, cursor_eight,
        udpSpec, or_zero, byte_eq_val, byte_val]

/-- Feed any finite partition to the actual translated loop, retaining
unread bytes when the header ends before the remaining pieces. -/
def udpPieces (pieces : List (List U8)) (state : udp.ReadHeader) (did : Bool) :
    Result (udp.Header × U8 × Bool ×
      Option (core.result.Result (fictionet_codec.parse.Fed udp.Header) udp.Error) ×
      List U8 × Bool) := do
  match pieces with
  | [] => udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state [] did
  | first :: later =>
    let (value, cursor, done, out, rest, polled) ←
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state first did
    if done then ok (value, cursor, done, out, rest ++ later.flatten, polled)
    else udpPieces later ⟨value, cursor, done, out⟩ polled

private theorem udp_pieces_join (pieces : List (List U8)) (state : udp.ReadHeader)
    (did : Bool) :
    udpPieces pieces state did =
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state pieces.flatten did := by
  induction pieces generalizing state did with
  | nil => rfl
  | cons first later ih =>
    rw [udpPieces, List.flatten_cons, udp_split]
    congr 1
    funext result
    rcases result with ⟨value, cursor, done, out, rest, polled⟩
    cases done <;> simp only [udpResume, uncurry, Bool.false_eq_true, ite_false, ite_true]
    exact ih ⟨value, cursor, false, out⟩ polled

/-- Observe a partition after every piece has been offered to the parser. -/
def udpReadPieces (pieces : List (List U8)) :
    Result (core.result.Result (Option udp.Header) udp.Error × List U8) := do
  let initial ← udp.Header.parser
  let (value, cursor, done, out, rest, _) ← udpPieces pieces initial false
  udpObserve ⟨value, cursor, done, out⟩ rest

/-- RFC 768 Format and Fields: every partition, including empty pieces,
gives exactly the grammar's values or error and unread suffix. -/
theorem udp_cut_refines (pieces : List (List U8)) :
    udpReadPieces pieces = ok (udpSpec pieces.flatten) := by
  obtain ⟨initial, constructor⟩ : ∃ initial, udp.Header.parser = ok initial := ⟨_, rfl⟩
  obtain ⟨result, loop⟩ := udp_loop_total initial pieces.flatten false
  rcases result with ⟨value, cursor, done, out, rest, polled⟩
  have refined := udp_refines pieces.flatten
  unfold udpRead at refined
  unfold udpReadPieces
  simp only [constructor, bind_ok, udp_pieces_join, loop] at refined ⊢
  simp only [udp.ReadHeader.Insts.Fictionet_coreSMU8.step, loop, bind_ok] at refined
  cases polled <;> simpa [uncurry] using refined

/-- RFC 768 Format and Fields: every encodable header's actual stored
encoder octets parse to its four values in the independent grammar. -/
theorem udp_encoder_spec (header : udp.Header) (fits : header.payload_length.val ≤ 65527) :
    ∃ encoded, udp.Header.emitter header = ok (.Ok encoded) ∧
      udpSpec encoded.bytes.val = (.Ok (some header), []) := by
  obtain ⟨encoded, initial, emitted, constructor, loop⟩ := udp_buffer_round_trip header fits
  refine ⟨encoded, emitted, ?_⟩
  have parsed : udpRead encoded.bytes.val = ok (.Ok (some header), []) := by
    simp [udpRead, constructor, udp.ReadHeader.Insts.Fictionet_coreSMU8.step,
      loop, udpObserve,
      udp.ReadHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next,
      core.option.Option.take, bind_ok]
  have refined := udp_refines encoded.bytes.val
  rw [parsed] at refined
  simpa only [Result.ok.injEq] using refined.symm

/-- Any source implementation obeying FIFO has the same complete parser
state, output, unread bytes and progress as the byte-sequence execution.
The source's hidden state may change even when an empty poll returns none. -/
theorem udp_source_independent {I : Type} (source : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop)
    (fifo : ∀ input, valid input → match held input with
      | [] => ∃ next, source.next input = ok (none, next) ∧ valid next ∧ held next = []
      | byte :: rest => ∃ next, source.next input = ok (some byte, next) ∧
          valid next ∧ held next = rest)
    (bytes : List U8) (state : udp.ReadHeader) (input : I) (did : Bool)
    (initial_valid : valid input) (available : held input = bytes) :
    ∃ (after : udp.ReadHeader) (next : I) (rest : List U8) (polled : Bool),
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop source state input did =
        ok (after.value, after.at, after.done, after.out, next, polled) ∧
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop bytesSource state bytes did =
        ok (after.value, after.at, after.done, after.out, rest, polled) ∧
      valid next ∧ held next = rest := by
  induction bytes generalizing state input did with
  | nil =>
    cases stopped : state.done with
    | true =>
      refine ⟨state, input, [], did, ?_, ?_, initial_valid, available⟩
      all_goals rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]; simp [stopped]
    | false =>
      have law := fifo input initial_valid
      rw [available] at law
      obtain ⟨next, call, next_valid, next_held⟩ := law
      refine ⟨state, next, [], did, ?_, ?_, next_valid, next_held⟩
      · rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
        simp [stopped, call]
      · rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
        simp [stopped, bytesSource]
  | cons byte tail ih =>
    cases stopped : state.done with
    | true =>
      refine ⟨state, input, byte :: tail, did, ?_, ?_, initial_valid, available⟩
      all_goals rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]; simp [stopped]
    | false =>
      have law := fifo input initial_valid
      rw [available] at law
      obtain ⟨next, call, next_valid, next_held⟩ := law
      obtain ⟨⟨result, after⟩, byte_call⟩ := udp_byte_total state byte
      let resumed := match result with
        | .Ok _ => after
        | .Err error => { after with done := true, out := some (.Err error) }
      obtain ⟨last, final, rest, polled, actual, listed, final_valid, final_held⟩ :=
        ih resumed next true next_valid next_held
      refine ⟨last, final, rest, polled, ?_, ?_, final_valid, final_held⟩
      · rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
        simp only [stopped, Bool.false_eq_true, ite_false, call, byte_call, bind_ok, uncurry]
        cases result <;> simpa only [resumed] using actual
      · rw [udp.ReadHeader.Insts.Fictionet_coreSMU8.step_loop]
        simp only [stopped, Bool.false_eq_true, ite_false, bytesSource,
          List.head?_cons, List.tail_cons, byte_call, bind_ok, uncurry]
        cases result <;> simpa only [resumed, bytesSource] using listed

/-- RFC 768 Format and Fields: the actual generic SM step refines the
grammar for any FIFO source, with the source law supplied as a parameter. -/
theorem udp_source_refines {I : Type} (source : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop)
    (fifo : ∀ input, valid input → match held input with
      | [] => ∃ next, source.next input = ok (none, next) ∧ valid next ∧ held next = []
      | byte :: rest => ∃ next, source.next input = ok (some byte, next) ∧
          valid next ∧ held next = rest)
    (input : I) (initial_valid : valid input) (now : fictionet_core.Time) :
    ∃ initial after next wake,
      udp.Header.parser = ok initial ∧
      udp.ReadHeader.Insts.Fictionet_coreSMU8.step source initial now input =
        ok (wake, after, next) ∧ valid next ∧
      udpObserve after (held next) = ok (udpSpec (held input)) := by
  obtain ⟨initial, constructor⟩ : ∃ initial, udp.Header.parser = ok initial := ⟨_, rfl⟩
  obtain ⟨after, next, rest, polled, actual, listed, next_valid, next_held⟩ :=
    udp_source_independent source held valid fifo (held input) initial input false initial_valid rfl
  have refined := udp_refines (held input)
  simp only [udpRead, constructor, bind_ok, udp.ReadHeader.Insts.Fictionet_coreSMU8.step,
    listed] at refined
  refine ⟨initial, after, next, if polled then some now else none, constructor, ?_,
    next_valid, ?_⟩
  · simp only [udp.ReadHeader.Insts.Fictionet_coreSMU8.step, actual, bind_ok, uncurry]
    cases after
    cases polled <;> rfl
  · rw [next_held]
    cases polled <;> simpa [uncurry] using refined

/-- Every successful call to the actual encoder produces octets that the
RFC grammar parses back to precisely the supplied header. -/
theorem udp_encoder_refines (header : udp.Header)
    (encoded : fictionet_codec.emit.PutArray 8#usize)
    (success : udp.Header.emitter header = ok (.Ok encoded)) :
    udpSpec encoded.bytes.val = (.Ok (some header), []) := by
  have fits : header.payload_length.val ≤ 65527 := by
    have spec := U16.checked_add_bv_spec header.payload_length 8#u16
    cases call : U16.checked_add header.payload_length 8#u16 with
    | none =>
      simp [udp.Header.emitter, call, lift, bind_ok,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at success
    | some length =>
      simp only [call] at spec
      scalar_tac
  obtain ⟨generated, call, grammar⟩ := udp_encoder_spec header fits
  have unique : generated = encoded := by
    have equal := call.symm.trans success
    simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using equal
  simpa only [unique] using grammar

#print axioms udp_encoder_refines
#print axioms udp_source_independent
#print axioms udp_source_refines
#print axioms udp_refines
#print axioms udp_cut_refines
#print axioms udp_encoder_spec
#print axioms icmp_code_total
#print axioms icmp_packet_too_big_code
#print axioms icmp_echo_code
#print axioms icmp_destination_code
#print axioms icmp_time_code
#print axioms icmp_parameter_code
#print axioms udp_byte_total
#print axioms tcp_fixed_total
#print axioms udp_loop_total
#print axioms udp_split
#print axioms authentication_minimum
#print axioms fragment_reserved_octet
#print axioms tcp_short_header
#print axioms mptcp_priority
#print axioms mptcp_priority_length
#print axioms udp_short_length
#print axioms udp_valid_length
#print axioms extension_split
#print axioms icmp_split
#print axioms icmp_byte_total
#print axioms udp_byte_work
#print axioms icmp_byte_work
#print axioms extension_byte_total
#print axioms udp_buffer_round_trip
#print axioms extension_byte_work
#print axioms icmp_loop_total
#print axioms extension_loop_total
#print axioms udp_output_once
#print axioms icmp_output_once
#print axioms extension_output_once

end LinkProofs
