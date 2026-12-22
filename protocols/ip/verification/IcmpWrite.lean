import IcmpWrite.Helpers

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
open Ipv4Write (wr wr_length wr_wr wr_wr' set_wr set_wr' wr_zero setSlice_wr u16_to_be_bytes)
open IcmpChecksum (toWire_wire natBytes_wire overwrite_wire wr_same wr_append byteAt_wr)

set_option autoImplicit false

namespace IcmpWrite

open IcmpWriteInternal

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The octets of a message's fields, from octet four on. -/
def fieldsOf : icmp.Message → List U8
  | .V4EchoReply e | .V4EchoRequest _ e | .V4InformationRequest e | .V4InformationReply e
  | .V6EchoRequest _ e | .V6EchoReply e =>
    Wire.beBytes 2 e.identifier.val ++ Wire.beBytes 2 e.sequence.val
  | .V4DestinationUnreachable _ m =>
    Wire.beBytes 4 (match m with | .Unused => 0 | .Mtu v => v.val)
  | .V4Redirect _ g => g.val
  | .V4ParameterProblem _ p => Wire.beBytes 4 (p.val * 2 ^ 24)
  | .V4TimestampRequest t | .V4TimestampReply t =>
    Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++
      Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val
  | .V6PacketTooBig w | .V6ParameterProblem _ w => Wire.beBytes 4 w.val
  | .V4SourceQuench | .V4TimeExceeded _ | .V6DestinationUnreachable _ | .V6TimeExceeded _ =>
    Wire.beBytes 4 0
  | .V4Unknown _ _ | .V6Unknown _ _ => []

theorem put_echo_spec (o : Slice U8) (e : icmp.Echo) (h : 8 ≤ o.length) :
    icmp.put_echo o e ⦃ o' => o'.val = wr o.val 4 (Wire.beBytes 2 e.identifier.val ++
      Wire.beBytes 2 e.sequence.val) ∧ o'.length = o.length ⦄ := by
  unfold icmp.put_echo
  step with IcmpChecksum.put16_spec o 4#usize e.identifier (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)
    as ⟨o1, v1, l1⟩
  step with IcmpChecksum.put16_spec o1 6#usize e.sequence (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega)
    as ⟨o2, v2, l2⟩
  refine ⟨?_, by rw [l2, l1]⟩
  rw [v2, v1]
  exact wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)

theorem put4_zero (o : Slice U8) (h : 8 ≤ o.length) :
    icmp.put32 o 4#usize 0#u32 ⦃ o' => o'.val = wr o.val 4 (Wire.beBytes 4 0) ∧ o'.length = o.length ⦄ :=
  put32_spec o 4#usize 0#u32 (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)

theorem put_fields_spec (m : icmp.Message) (o : Slice U8) (h : 4 + (fieldsOf m).length ≤ o.length) :
    icmp.put_fields m o ⦃ o' => o'.val = wr o.val 4 (fieldsOf m) ∧ o'.length = o.length ⦄ := by
  have hav : o.val.length = o.length := rfl
  have k4 : (4#usize : Usize).val = 4 := rfl
  unfold icmp.put_fields
  cases m with
  | V4EchoReply e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4EchoRequest _ e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4InformationRequest e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4InformationReply e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6EchoRequest _ e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6EchoReply e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4SourceQuench => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4TimeExceeded _ => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6DestinationUnreachable _ => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6TimeExceeded _ => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6PacketTooBig w =>
    exact put32_spec o 4#usize w (by simp [fieldsOf, Wire.beBytes] at h; rw [k4]; omega)
  | V6ParameterProblem _ w =>
    exact put32_spec o 4#usize w (by simp [fieldsOf, Wire.beBytes] at h; rw [k4]; omega)
  | V4Unknown _ _ => simp [fieldsOf, wr]
  | V6Unknown _ _ => simp [fieldsOf, wr]
  | V4DestinationUnreachable c mtu =>
    have h8 : 8 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    cases mtu with
    | Unused => simp only [bind_ok]; exact put4_zero o h8
    | Mtu v =>
      simp only [bind_ok]
      apply WP.spec_mono (put32_spec o 4#usize (UScalar.cast .U32 v) (by rw [k4]; omega))
      intro o' ho'
      simpa [fieldsOf, U16.cast_U32_val_eq] using ho'
  | V4ParameterProblem c p =>
    have h8 : 8 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    simp only [lift, bind_ok]
    step as ⟨q, hq, _⟩
    apply WP.spec_mono (put32_spec o 4#usize q (by rw [k4]; omega))
    intro o' ho'
    have pl : p.val < 256 := by have := p.hBounds; simpa using this
    have qv : q.val = p.val * 2 ^ 24 := by
      rw [hq, U8.cast_U32_val_eq, Nat.shiftLeft_eq]
      have : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      rw [this]; omega
    simpa [fieldsOf, qv] using ho'
  | V4TimestampRequest t =>
    have h20 : 20 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    step with put_echo_spec o t.echo (by omega) as ⟨o1, v1, l1⟩
    step with put32_spec o1 8#usize t.originate (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega)
      as ⟨o2, v2, l2⟩
    step with put32_spec o2 12#usize t.receive (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega)
      as ⟨o3, v3, l3⟩
    step with put32_spec o3 16#usize t.transmit (by simp only [show (16#usize : Usize).val = 16 from rfl]; omega)
      as ⟨o4, v4, l4⟩
    refine ⟨?_, by rw [l4, l3, l2, l1]⟩
    rw [v4, v3, v2, v1, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)]
    simp [fieldsOf]
  | V4TimestampReply t =>
    have h20 : 20 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    step with put_echo_spec o t.echo (by omega) as ⟨o1, v1, l1⟩
    step with put32_spec o1 8#usize t.originate (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega)
      as ⟨o2, v2, l2⟩
    step with put32_spec o2 12#usize t.receive (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega)
      as ⟨o3, v3, l3⟩
    step with put32_spec o3 16#usize t.transmit (by simp only [show (16#usize : Usize).val = 16 from rfl]; omega)
      as ⟨o4, v4, l4⟩
    refine ⟨?_, by rw [l4, l3, l2, l1]⟩
    rw [v4, v3, v2, v1, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)]
    simp [fieldsOf]
  | V4Redirect c g =>
    have h8 : 8 ≤ o.length := by simp [fieldsOf] at h; omega
    simp only [lift, bind_ok]
    step as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice g)
      (by simp [hsl, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
    have e : (back s2).val = wr o.val 4 g.val := by
      rw [hback, hs2, Slice.setSlice!_val]
      simp only [Array.to_slice, Slice.from_val]
      rw [setSlice_wr _ _ _ (by simp; omega)]
    refine ⟨by simpa [fieldsOf] using e, ?_⟩
    show (back s2).val.length = o.val.length
    rw [e, wr_length _ _ _ (by simp; omega)]

theorem sent_fields (x : icmp.Message) (n : Usize) (h : icmp.sent_length x = ok (.Ok n)) :
    n.val = 4 + (fieldsOf x).length := by
  cases x with
  | V4Unknown _ _ => simp [icmp.sent_length] at h
  | V6Unknown k _ =>
    simp only [icmp.sent_length, icmp.header_length] at h
    split at h <;> simp at h
    subst h; simp [fieldsOf]
  | V4TimestampRequest _ | V4TimestampReply _ =>
    simp [icmp.sent_length] at h; subst h; simp [fieldsOf, Wire.beBytes]
  | V4Redirect _ g =>
    simp [icmp.sent_length] at h; subst h; simp [fieldsOf]
  | _ =>
    simp [icmp.sent_length] at h; subst h; simp [fieldsOf, Wire.beBytes]

theorem write_tail (out : Slice U8) (kind code : U8) (cs : U16) (m : icmp.Message) (n : Usize)
    (hn : n.val = 4 + (fieldsOf m).length) :
    (if Slice.len out < n then ok (core.result.Result.Err icmp.Error.Length, out) else do
        let out1 ← Slice.update out 0#usize kind
        let out2 ← Slice.update out1 1#usize code
        let out3 ← icmp.put16 out2 2#usize cs
        let out4 ← icmp.put_fields m out3
        ok (core.result.Result.Ok n, out4)) ⦃ r => match r.1 with
      | .Err e => e = .Length ∧ out.length < n.val ∧ r.2 = out
      | .Ok k => k = n ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
          r.2.val = [kind, code] ++ Wire.beBytes 2 cs.val ++ fieldsOf m ++ out.val.drop n.val ⦄ := by
  have hav : out.val.length = out.length := rfl
  split
  · rename_i hlt; simp only [WP.spec_ok]; exact ⟨trivial, by scalar_tac, trivial⟩
  rename_i hlen
  have hl : n.val ≤ out.length := by scalar_tac
  step as ⟨o1, ho1⟩
  have v1 : o1.val = wr out.val 0 [kind] := by
    rw [ho1, Slice.set_val_eq]; exact set_wr _ _ _ (by simp; omega)
  step as ⟨o2, ho2⟩
  have v2 : o2.val = wr out.val 0 [kind, code] := by
    rw [ho2, Slice.set_val_eq, v1]; exact set_wr' _ _ _ _ _ (by simp) (by simp; omega)
  have l2 : o2.length = out.length := by
    show o2.val.length = out.val.length; rw [v2, wr_length _ _ _ (by simp; omega)]
  step with IcmpChecksum.put16_spec o2 2#usize cs (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega)
    as ⟨o3, v3, l3⟩
  step with put_fields_spec m o3 (by omega) as ⟨o4, v4, l4⟩
  refine ⟨hl, by rw [l4, l3, l2], ?_⟩
  have hwl2 : (wr out.val 0 [kind, code]).length = out.val.length := wr_length _ _ _ (by simp; omega)
  rw [v4, v3, v2, wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega),
    wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega), wr_zero]
  have hln : ([kind, code] ++ (Wire.beBytes 2 cs.val ++ fieldsOf m)).length = n.val := by
    simp [Wire.length_beBytes]; omega
  rw [hln]; simp [List.append_assoc]


theorem write_ok_cases (hd : icmp.Header) (out : Slice U8) :
    icmp.write hd out ⦃ r =>
      match r.1 with
      | .Err _ => r.2 = out
      | .Ok n =>
        ∃ fam k c, icmp.kind_and_code hd.message = ok (fam, k, c) ∧
          icmp.check_sent_code fam k c = ok (.Ok ()) ∧
          icmp.check_next_hop_mtu hd.message = ok (.Ok ()) ∧
          icmp.sent_length hd.message = ok (.Ok n) ∧
          n.val = 4 + (fieldsOf hd.message).length ∧
          n.val ≤ out.length ∧ r.2.length = out.length ∧
          r.2.val = [k, c] ++ Wire.beBytes 2 hd.checksum.val ++ fieldsOf hd.message ++ out.val.drop n.val ⦄ := by
  unfold icmp.write
  obtain ⟨⟨fam, k, c⟩, hk⟩ : ∃ t, icmp.kind_and_code hd.message = ok t := by
    cases hd.message <;> simp [icmp.kind_and_code]
  obtain ⟨r, hr⟩ : ∃ r, icmp.check_sent_code fam k c = ok r := by
    unfold icmp.check_sent_code
    cases fam <;> dsimp only <;> split <;> (try simp only [bind_ok]) <;> (try split) <;> simp
  obtain ⟨r1, hr1⟩ : ∃ r, icmp.check_next_hop_mtu hd.message = ok r := by
    unfold icmp.check_next_hop_mtu
    split <;> (try split) <;> (try split) <;> simp
  obtain ⟨r2, hr2⟩ : ∃ r, icmp.sent_length hd.message = ok r := by
    cases hd.message <;> simp only [icmp.sent_length, icmp.header_length] <;> (try split) <;> simp
  apply WP.spec_bind (show icmp.kind_and_code hd.message ⦃ t => (fam, k, c) = t ⦄ by rw [hk]; simp)
  rintro ⟨fam', k', c'⟩ h1; simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
  apply WP.spec_bind (show icmp.check_sent_code fam k c ⦃ x => r = x ⦄ by rw [hr]; simp)
  intro x hx; subst hx
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (show icmp.check_next_hop_mtu hd.message ⦃ x => r1 = x ⦄ by rw [hr1]; simp)
  intro x1 hx1; subst hx1
  cases r1 with
  | Err e =>
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u1 =>
  simp only [bind_ok]
  apply WP.spec_bind (show icmp.sent_length hd.message ⦃ x => r2 = x ⦄ by rw [hr2]; simp)
  intro x2 hx2; subst hx2
  cases r2 with
  | Err e =>
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok n2 =>
  simp only [bind_ok]
  have hn := sent_fields hd.message n2 hr2
  apply WP.spec_mono (write_tail out k c hd.checksum hd.message n2 hn)
  rintro ⟨res, o⟩ hres
  dsimp only at hres ⊢
  cases res with
  | Err e => exact hres.2.2
  | Ok n =>
    obtain ⟨rfl, hle, hl, hv⟩ := hres
    exact ⟨fam, k, c, hk, hr, hr1, hr2, hn, hle, hl, hv⟩


private theorem run_bind {α β : Type} {first : Result α} {v : α} {rest : α → Result β} {r : Result β}
    (run : first = ok v) (next : rest v = r) : (do let x ← first; rest x) = r := by
  rw [run, bind_ok, next]

/-- The eight-octet messages a host answers with, with the Type and Code each
is sent under: IPv4 Echo Reply, Destination Unreachable without an MTU and Time
Exceeded (RFC 792; codes to 15, RFC 1122 3.2.2.1 and RFC 1812 5.2.7.1), IPv6
Echo Reply, Destination Unreachable, Time Exceeded and Parameter Problem
(RFC 4443 3 and 4; Destination Unreachable codes to 6, Parameter Problem codes
to 3, RFC 7112). -/
inductive Sends : icmp.Message → U8 → U8 → Prop
  | v4EchoReply (e : icmp.Echo) : Sends (.V4EchoReply e) 0#u8 0#u8
  | v4Unreachable (code : U8) (le : code.val ≤ 15) (noMtu : code.val ≠ 4) :
      Sends (.V4DestinationUnreachable code .Unused) 3#u8 code
  | v4TimeExceeded (code : U8) (le : code.val ≤ 1) : Sends (.V4TimeExceeded code) 11#u8 code
  | v6EchoReply (e : icmp.Echo) : Sends (.V6EchoReply e) 129#u8 0#u8
  | v6Unreachable (code : U8) (le : code.val ≤ 6) : Sends (.V6DestinationUnreachable code) 1#u8 code
  | v6TimeExceeded (code : U8) (le : code.val ≤ 1) : Sends (.V6TimeExceeded code) 3#u8 code
  | v6ParameterProblem (code : U8) (pointer : U32) (le : code.val ≤ 3) :
      Sends (.V6ParameterProblem code pointer) 4#u8 code

/-- `icmp::write` writes every message of `Sends` that has room: Type, Code,
checksum and fields in the first eight octets, the rest unchanged. -/
theorem write_sends {m : icmp.Message} {k c : U8} (sends : Sends m k c) (cs : U16)
    (out : Slice U8) (room : 8 ≤ out.length) :
    ∃ o, icmp.write { checksum := cs, message := m } out = ok (.Ok 8#usize, o) ∧
      o.length = out.length ∧
      o.val = [k, c] ++ Wire.beBytes 2 cs.val ++ fieldsOf m ++ out.val.drop 8 := by
  obtain ⟨fam, hk, hcode, hmtu, hlen⟩ : ∃ fam, icmp.kind_and_code m = ok (fam, k, c) ∧
      icmp.check_sent_code fam k c = ok (.Ok ()) ∧ icmp.check_next_hop_mtu m = ok (.Ok ()) ∧
      icmp.sent_length m = ok (.Ok 8#usize) := by
    cases sends with
    | v4EchoReply e => exact ⟨.V4, rfl, by unfold icmp.check_sent_code; exact ite_eq_left (le_refl 0#u8), rfl, rfl⟩
    | v4Unreachable _ le noMtu =>
      have h15 : c ≤ 15#u8 := by scalar_tac
      have h4 : c ≠ 4#u8 := by scalar_tac
      exact ⟨.V4, rfl, by unfold icmp.check_sent_code; exact ite_eq_left h15, by simp [icmp.check_next_hop_mtu, h4], rfl⟩
    | v4TimeExceeded _ le =>
      have h1 : c ≤ 1#u8 := by scalar_tac
      exact ⟨.V4, rfl, by unfold icmp.check_sent_code; exact ite_eq_left h1, rfl, rfl⟩
    | v6EchoReply e => exact ⟨.V6, rfl, by unfold icmp.check_sent_code; exact run_bind rfl (ite_eq_left (le_refl 0#u8)), rfl, rfl⟩
    | v6Unreachable _ le =>
      have h6 : c ≤ 6#u8 := by scalar_tac
      exact ⟨.V6, rfl, by unfold icmp.check_sent_code; exact run_bind rfl (ite_eq_left h6), rfl, rfl⟩
    | v6TimeExceeded _ le =>
      have h1 : c ≤ 1#u8 := by scalar_tac
      exact ⟨.V6, rfl, by unfold icmp.check_sent_code; exact run_bind rfl (ite_eq_left h1), rfl, rfl⟩
    | v6ParameterProblem _ pointer le =>
      have h3 : c ≤ 3#u8 := by scalar_tac
      exact ⟨.V6, rfl, by unfold icmp.check_sent_code; exact run_bind rfl (ite_eq_left h3), rfl, rfl⟩
  obtain ⟨⟨r, o⟩, run, post⟩ := Ipv4Write.ok_of_spec (write_tail out k c cs m 8#usize (sent_fields m _ hlen))
  have h8 : (8#usize : Usize).val = 8 := rfl
  cases r with
  | Err e => exact absurd post.2.1 (by omega)
  | Ok n =>
    obtain ⟨rfl, -, len, val⟩ := post
    refine ⟨o, ?_, len, val⟩
    unfold icmp.write
    simp only [hk, bind_ok, uncurry_apply_pair, hcode, core.result.Result.Insts.CoreOpsTry.branch, hmtu, hlen]
    exact run

/-! ## The top theorems: `write` followed by `seal4` and `seal6` -/

/-- RFC 792, RFC 1122 3.2.2, RFC 1191 4, RFC 1812 5.2.7.1 and RFC 6633 3,
sending an ICMP message: `icmp::write` followed by `icmp::seal4` produces an
encoding (`Icmp4Encodes`) of the ICMP message over the caller's data after the
header (for fixed-length messages when no trailing octets follow; for error
messages when the caller's data holds a quoted IPv4 header). Source Quench and
unknown ICMP types are never accepted, and any refusal leaves `out` untouched. -/
theorem icmp4_write_seal (hd : icmp.Header) (out : Slice U8)
    (hdata : match hd.message with
      | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
        let q := (wire out.val).drop 8
        q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
      | .V4ParameterProblem c p =>
        let q := (wire out.val).drop 8
        (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
        (c.val = 0 ∧ p.val = 0 ∧ V4BadIhlReportable q)
      | .V4TimestampRequest _ | .V4TimestampReply _ => out.length = 20
      | .V4InformationRequest _ | .V4InformationReply _ => out.length = 8
      | _ => True) :
    (do
      let (r, o) ← icmp.write hd out
      match r with
      | .Ok n =>
        let (ok', o') ← icmp.seal4 o
        ok (core.result.Result.Ok (n, ok'), o')
      | .Err e => ok (core.result.Result.Err e, o)) ⦃ res =>
      match res.1 with
      | .Err _ => res.2 = out
      | .Ok (n, ok') =>
        ok' = true ∧ res.2.length = out.length ∧
        (wire res.2.val).drop n.val = (wire out.val).drop n.val ∧
        match hd.message with
        | .V4EchoReply e =>
          Icmp4Encodes (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4DestinationUnreachable c m =>
          Icmp4Encodes (.destinationUnreachable (BitVec.ofNat 8 c.val)
            (match m with | .Unused => none | .Mtu v => some (BitVec.ofNat 16 v.val))
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4Redirect c g =>
          Icmp4Encodes (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4))
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4EchoRequest _ e =>
          Icmp4Encodes (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4TimeExceeded c =>
          Icmp4Encodes (.timeExceeded (BitVec.ofNat 8 c.val) ((wire out.val).drop 8)) (wire res.2.val)
        | .V4ParameterProblem c p =>
          Icmp4Encodes (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4TimestampRequest t =>
          Icmp4Encodes (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val)
            (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
            (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val)) (wire res.2.val)
        | .V4TimestampReply t =>
          Icmp4Encodes (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
            (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
            (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val)) (wire res.2.val)
        | .V4InformationRequest e =>
          Icmp4Encodes (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val)) (wire res.2.val)
        | .V4InformationReply e =>
          Icmp4Encodes (.informationReply 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val)) (wire res.2.val)
        | .V4SourceQuench | .V4Unknown _ _ => False
        | _ => True ⦄ := by
  apply WP.spec_bind (write_ok_cases hd out)
  rintro ⟨r, o⟩ hr
  dsimp only at hr ⊢
  cases r with
  | Err e => change ok (core.result.Result.Err e, o) ⦃ _ ⦄; rw [WP.spec_ok]; exact hr
  | Ok n =>
  obtain ⟨fam, k, c, hkc, hsc, hmtu, hsl, hnf, hle, hol, hov⟩ := hr
  have h4 : 4 ≤ o.length := by omega
  apply WP.spec_bind (IcmpChecksum.icmp4_seal o)
  rintro ⟨ok', o'⟩ ⟨hl', _, hok⟩
  dsimp only at hl' hok ⊢
  obtain ⟨rfl, hwc, hpres⟩ := hok h4
  change ok (core.result.Result.Ok (n, true), o') ⦃ _ ⦄; rw [WP.spec_ok]
  have hlen' : (wire o'.val).length = out.length := by simp [Slice.length] at hl' hol ⊢; omega
  have hlen_o' : o'.val.length = out.length := by
    rw [← List.length_map (f := fun (x : U8) => UInt8.ofBitVec x.bv)]; exact hlen'
  have hlen_ge : n.val ≤ (wire o'.val).length := by omega
  have hcv : ChecksumVerifies (wire o'.val) :=
    checksum_verifies_of_withChecksum _ 2 rfl (by omega) hwc
  have hdrop_n : (wire o'.val).drop n.val = (wire out.val).drop n.val := by
    have h1 := seal_preserves_drop o.val o'.val n.val (by omega) hl' hpres
    rw [h1, hov, List.map_append, List.map_drop, List.drop_left' (by simp [Wire.beBytes]; omega)]
  refine ⟨rfl, hl'.trans hol, hdrop_n, ?_⟩
  have hb0 : byteAt (wire o'.val) 0 = k.val := by
    rw [hpres 0 (by omega) (by omega), hov]; simp [byteAt]
  have hb1 : byteAt (wire o'.val) 1 = c.val := by
    rw [hpres 1 (by omega) (by omega), hov]; simp [byteAt]
  have hbe : ∀ j, 4 ≤ j → byteAt (wire o'.val) j = byteAt (wire o.val) j :=
    fun j hj => hpres j (by omega) (by omega)
  have hbe16 : ∀ j, 4 ≤ j → be16 (wire o'.val) j = be16 (wire o.val) j := fun j hj => by
    rw [be16_eq, be16_eq, hbe j hj, hbe (j + 1) (by omega)]
  have hbe32 : ∀ j, 4 ≤ j → be32 (wire o'.val) j = be32 (wire o.val) j := fun j hj => by
    rw [be32_eq, be32_eq, hbe j hj, hbe (j + 1) (by omega), hbe (j + 2) (by omega), hbe (j + 3) (by omega)]
  cases hmsg : hd.message with
  | V6DestinationUnreachable _ | V6PacketTooBig _ | V6TimeExceeded _ | V6ParameterProblem _ _
  | V6EchoRequest _ _ | V6EchoReply _ | V6Unknown _ _ => trivial
  | V4SourceQuench =>
    rw [hmsg] at hkc; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    exact (sent_code_v4 4#u8 0#u8 hsc).1 rfl
  | V4Unknown _ _ =>
    rw [hmsg] at hsl; simp [icmp.sent_length] at hsl
  | V4EchoReply e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 0 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 0#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 0#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv] at herr; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, hid, hseq, hd8]
  | V4EchoRequest cd e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, hcd⟩ := hkc
    have hc0 : c = 0#u8 :=
      UScalar.eq_of_val_eq (by rw [(sent_code_v4 8#u8 c hsc).2.2.2.2 (Or.inr (Or.inl rfl))]; rfl)
    subst hc0; subst hcd
    change byteAt (wire o'.val) 0 = 8 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 8#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 8#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets], trivial, rfl⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv] at herr; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, hid, hseq, hd8]
  | V4InformationRequest e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 15 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen8 : (wire o'.val).length = 8 := by omega
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 15#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 15#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen8, hcv] at herr
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen8, hid, hseq]
  | V4InformationReply e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 16 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen8 : (wire o'.val).length = 8 := by omega
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 16#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 16#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen8, hcv] at herr
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen8, hid, hseq]
  | V4TimestampRequest t =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 13 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen20 : (wire o'.val).length = 20 := by omega
    have hid : be16 (wire o'.val) 4 = t.echo.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 13#u8 0#u8 hd.checksum []
        (Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val ++
          Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = t.echo.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 13#u8 0#u8 hd.checksum (Wire.beBytes 2 t.echo.identifier.val)
        (Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val ++
          Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    have horig : be32 (wire o'.val) 8 = t.originate.val := by
      rw [hbe32 8 (by omega), hov]
      have h := be32_fields 13#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val)
        (Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.originate.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hrecv : be32 (wire o'.val) 12 = t.receive.val := by
      rw [hbe32 12 (by omega), hov]
      have h := be32_fields 13#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val)
        (Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.receive.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hxmit : be32 (wire o'.val) 16 = t.transmit.val := by
      rw [hbe32 16 (by omega), hov]
      have h := be32_fields 13#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++
          Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val)
        (out.val.drop n.val)
        t.transmit.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen20, hcv] at herr
    · unfold icmp4Meaning
      simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen20, hid, hseq, horig, hrecv, hxmit]
  | V4TimestampReply t =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 14 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen20 : (wire o'.val).length = 20 := by omega
    have hid : be16 (wire o'.val) 4 = t.echo.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 14#u8 0#u8 hd.checksum []
        (Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val ++
          Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = t.echo.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 14#u8 0#u8 hd.checksum (Wire.beBytes 2 t.echo.identifier.val)
        (Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val ++
          Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    have horig : be32 (wire o'.val) 8 = t.originate.val := by
      rw [hbe32 8 (by omega), hov]
      have h := be32_fields 14#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val)
        (Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.originate.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hrecv : be32 (wire o'.val) 12 = t.receive.val := by
      rw [hbe32 12 (by omega), hov]
      have h := be32_fields 14#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val)
        (Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.receive.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hxmit : be32 (wire o'.val) 16 = t.transmit.val := by
      rw [hbe32 16 (by omega), hov]
      have h := be32_fields 14#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++
          Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val)
        (out.val.drop n.val)
        t.transmit.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen20, hcv] at herr
    · unfold icmp4Meaning
      simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen20, hid, hseq, horig, hrecv, hxmit]
  | V4DestinationUnreachable code mtu =>
    rw [hmsg] at hkc hmtu hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 3 at hb0
    have hc15 : code.val ≤ 15 := (sent_code_v4 3#u8 code hsc).2.1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ (wire o'.val).length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hcode4 : (code.val = 4) ↔ ∃ v, mtu = .Mtu v := by
      cases mtu with
      | Unused =>
        constructor
        · intro e; have hc4 : code = 4#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl)
          subst hc4; simp [icmp.check_next_hop_mtu] at hmtu
        · rintro ⟨_, h⟩; cases h
      | Mtu v =>
        constructor
        · intro _; exact ⟨v, rfl⟩
        · intro _
          by_cases hc4 : code = 4#u8
          · rw [hc4]; rfl
          · simp [icmp.check_next_hop_mtu, hc4] at hmtu
    have hw4 : be32 (wire o'.val) 4 = mtuNat mtu := by
      rw [hbe32 4 (by omega), hov]
      have hl : mtuNat mtu < 2 ^ 32 := by
        cases mtu with | Unused => norm_num [mtuNat] | Mtu v => simp only [mtuNat]; have := u16_val_lt v; omega
      have h := be32_fields 3#u8 code hd.checksum [] (out.val.drop n.val) (mtuNat mtu) hl
      cases mtu <;> simpa only [fieldsOf, mtuNat, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    dsimp only
    exact icmp4_encodes_unreach (wire o'.val) ((wire out.val).drop 8) code mtu
      h8 hcv hwc hb0 hb1 hc15 hd8 hdata hcode4 hw4
  | V4Redirect code g =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 5 at hb0
    have hc3 : code.val ≤ 3 := (sent_code_v4 5#u8 code hsc).2.2.1 rfl
    simp [fieldsOf] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hout_len : out.val.length = out.length := rfl
    have hout28 : 28 ≤ out.val.length := by have := hdata.1; simp at this; omega
    have hlen28 : 28 ≤ o'.val.length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hg : be32 (wire o'.val) 4 = beNat (wire g.val) 0 4 := by
      rw [hbe32 4 (by omega), hov]
      unfold be32
      have hsp : [5#u8, code] ++ Wire.beBytes 2 hd.checksum.val ++ fieldsOf (.V4Redirect code g) ++ out.val.drop n.val =
          ([5#u8, code] ++ Wire.beBytes 2 hd.checksum.val) ++ (g.val ++ out.val.drop n.val) := by
        simp [fieldsOf, List.append_assoc]
      rw [hsp]
      change beNat (wire (([5#u8, code] ++ Wire.beBytes 2 hd.checksum.val) ++ (g.val ++ out.val.drop n.val)))
        ([5#u8, code] ++ Wire.beBytes 2 hd.checksum.val).length 4 = _
      rw [beNat_append_right, beNat_append_left _ _ 0 4 (by simp)]
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, icmp4UnusedOctets],
      hdata, by simp; omega⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv, hd8] at herr
      · omega
      · have h1 := hdata.1; have h2 := hdata.2.2.2; simp at h1 h2; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, hd8, hg]
  | V4TimeExceeded code =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 11 at hb0
    have hc1 : code.val ≤ 1 := (sent_code_v4 11#u8 code hsc).2.2.2.1 (Or.inl rfl)
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hout_len : out.val.length = out.length := rfl
    have hout28 : 28 ≤ out.val.length := by have := hdata.1; simp at this; omega
    have hlen28 : 28 ≤ o'.val.length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = 0 := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 11#u8 code hd.checksum [] (out.val.drop n.val) 0 (by norm_num)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, ?_, hdata, by simp; omega⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv, hd8] at herr
      · omega
      · have h1 := hdata.1; have h2 := hdata.2.2.2; simp at h1 h2; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, hd8]
    · intro k' hk'
      dsimp only at hk' ⊢
      simp [icmpType, hb0, icmp4UnusedOctets] at hk'
      rw [be32_eq] at hw4
      change ((byteAt (wire o'.val) 4 * 256 + byteAt (wire o'.val) 5) * 256 +
        byteAt (wire o'.val) 6) * 256 + byteAt (wire o'.val) 7 = 0 at hw4
      have := byteAt_lt (wire o'.val) 4; have := byteAt_lt (wire o'.val) 5
      have := byteAt_lt (wire o'.val) 6; have := byteAt_lt (wire o'.val) 7
      rcases hk' with rfl | rfl | rfl | rfl <;> omega
  | V4ParameterProblem code ptr =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 12 at hb0
    have hc1 : code.val ≤ 1 := (sent_code_v4 12#u8 code hsc).2.2.2.1 (Or.inr rfl)
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ (wire o'.val).length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = ptr.val * 2 ^ 24 := by
      rw [hbe32 4 (by omega), hov]
      have := u8_val_lt ptr
      have h := be32_fields 12#u8 code hd.checksum [] (out.val.drop n.val) (ptr.val * 2 ^ 24) (by norm_num; omega)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    exact icmp4_encodes_param (wire o'.val) ((wire out.val).drop 8) code ptr
      h8 hcv hwc hb0 hb1 hc1 hd8 hdata hw4

/-- RFC 4443 sections 2.3, 3 and 4, sending an ICMPv6 message: `icmp::write`
followed by `icmp::seal6` produces an encoding (`Icmp6Encodes`) of the ICMPv6
message over the caller's data after the header, for every ICMPv6 message the
writer accepts. Any refusal leaves `out` untouched. -/
theorem icmp6_write_seal (src dst : U128) (hd : icmp.Header) (out : Slice U8) :
    (do
      let (r, o) ← icmp.write hd out
      match r with
      | .Ok n =>
        let (ok', o') ← icmp.seal6 src dst o
        ok (core.result.Result.Ok (n, ok'), o')
      | .Err e => ok (core.result.Result.Err e, o)) ⦃ res =>
      match res.1 with
      | .Err _ => res.2 = out
      | .Ok (n, ok') =>
        ok' = true ∧ res.2.length = out.length ∧
        (wire res.2.val).drop n.val = (wire out.val).drop n.val ∧
        match hd.message with
        | .V6DestinationUnreachable c =>
          Icmp6Encodes src.bv dst.bv (.destinationUnreachable (BitVec.ofNat 8 c.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6PacketTooBig mtu =>
          Icmp6Encodes src.bv dst.bv (.packetTooBig (BitVec.ofNat 32 mtu.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6TimeExceeded c =>
          Icmp6Encodes src.bv dst.bv (.timeExceeded (BitVec.ofNat 8 c.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6ParameterProblem c p =>
          Icmp6Encodes src.bv dst.bv (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6EchoRequest _ e =>
          Icmp6Encodes src.bv dst.bv (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val) ((wire out.val).drop 8)) (wire res.2.val)
        | .V6EchoReply e =>
          Icmp6Encodes src.bv dst.bv (.echoReply 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val) ((wire out.val).drop 8)) (wire res.2.val)
        | .V6Unknown k c =>
          Icmp6Encodes src.bv dst.bv
            (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire out.val).drop 4)
             else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire out.val).drop 4))
            (wire res.2.val)
        | _ => True ⦄ := by
  apply WP.spec_bind (write_ok_cases hd out)
  rintro ⟨r, o⟩ hr
  dsimp only at hr ⊢
  cases r with
  | Err e => change ok (core.result.Result.Err e, o) ⦃ _ ⦄; rw [WP.spec_ok]; exact hr
  | Ok n =>
  obtain ⟨fam, k, c, hkc, hsc, hmtu, hsl, hnf, hle, hol, hov⟩ := hr
  have h4 : 4 ≤ o.length := by omega
  apply WP.spec_bind (IcmpChecksum.icmp6_seal src dst o)
  rintro ⟨ok', o'⟩ ⟨hl', _, hok⟩
  dsimp only at hl' hok ⊢
  obtain ⟨rfl, hwc, hpres⟩ := hok h4
  change ok (core.result.Result.Ok (n, true), o') ⦃ _ ⦄; rw [WP.spec_ok]
  have hlen' : (wire o'.val).length = out.length := by simp [Slice.length] at hl' hol ⊢; omega
  have hlen_o' : o'.val.length = out.length := by
    rw [← List.length_map (f := fun (x : U8) => UInt8.ofBitVec x.bv)]; exact hlen'
  have hlen_ge : n.val ≤ (wire o'.val).length := by omega
  have hcv : Icmp6ChecksumVerifies src.bv dst.bv (wire o'.val) := by
    unfold Icmp6ChecksumVerifies
    have hplen : (pseudoHeader6 src.bv dst.bv (wire o'.val).length nhIcmpv6).length = 40 := by
      rw [IcmpChecksum.pseudo_wire, List.length_map, IcmpChecksum.pseudo_length]
    exact checksum_verifies_of_withChecksum _ 42 rfl (by rw [List.length_append, hplen]; omega) hwc
  have hdrop_n : (wire o'.val).drop n.val = (wire out.val).drop n.val := by
    have h1 := seal_preserves_drop o.val o'.val n.val (by omega) hl' hpres
    rw [h1, hov, List.map_append, List.map_drop, List.drop_left' (by simp [Wire.beBytes]; omega)]
  refine ⟨rfl, hl'.trans hol, hdrop_n, ?_⟩
  have hb0 : byteAt (wire o'.val) 0 = k.val := by
    rw [hpres 0 (by omega) (by omega), hov]; simp [byteAt]
  have hb1 : byteAt (wire o'.val) 1 = c.val := by
    rw [hpres 1 (by omega) (by omega), hov]; simp [byteAt]
  have hbe : ∀ j, 4 ≤ j → byteAt (wire o'.val) j = byteAt (wire o.val) j :=
    fun j hj => hpres j (by omega) (by omega)
  have hbe16 : ∀ j, 4 ≤ j → be16 (wire o'.val) j = be16 (wire o.val) j := fun j hj => by
    rw [be16_eq, be16_eq, hbe j hj, hbe (j + 1) (by omega)]
  have hbe32 : ∀ j, 4 ≤ j → be32 (wire o'.val) j = be32 (wire o.val) j := fun j hj => by
    rw [be32_eq, be32_eq, hbe j hj, hbe (j + 1) (by omega), hbe (j + 2) (by omega), hbe (j + 3) (by omega)]
  cases hmsg : hd.message with
  | V4EchoReply _ | V4DestinationUnreachable _ _ | V4SourceQuench | V4Redirect _ _
  | V4EchoRequest _ _ | V4TimeExceeded _ | V4ParameterProblem _ _ | V4TimestampRequest _
  | V4TimestampReply _ | V4InformationRequest _ | V4InformationReply _ | V4Unknown _ _ => trivial
  | V6DestinationUnreachable code =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 1 at hb0
    have hc6 : code.val ≤ 6 := (sent_code_v6 1#u8 code hsc).1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = 0 := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 1#u8 code hd.checksum [] (out.val.drop n.val) 0 (by norm_num)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, hw4], by simp [icmpType, hb0],
      by simp [icmpType, icmpCode, hb0, hb1, hc6], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, hd8]
  | V6PacketTooBig mtu =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 2 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = mtu.val := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 2#u8 0#u8 hd.checksum [] (out.val.drop n.val) mtu.val (u32_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb0, hb1],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, hb0, icmp6IsKnown, hnot8, hd8, hw4]
  | V6TimeExceeded code =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 3 at hb0
    have hc1 : code.val ≤ 1 := (sent_code_v6 3#u8 code hsc).2.2.1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = 0 := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 3#u8 code hd.checksum [] (out.val.drop n.val) 0 (by norm_num)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, hw4], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb0, hb1, hc1], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, hd8]
  | V6ParameterProblem code ptr =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 4 at hb0
    have hc3 : code.val ≤ 3 := (sent_code_v6 4#u8 code hsc).2.2.2.1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = ptr.val := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 4#u8 code hd.checksum [] (out.val.drop n.val) ptr.val (u32_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb0, hb1, hc3]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, hd8, hw4]
  | V6EchoRequest cd e =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, hcd⟩ := hkc
    have hc0 : c = 0#u8 :=
      UScalar.eq_of_val_eq (by rw [(sent_code_v6 128#u8 c hsc).2.2.2.2 (Or.inl rfl)]; rfl)
    subst hc0; subst hcd
    change byteAt (wire o'.val) 0 = 128 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 128#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 128#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb1],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, hd8, hid, hseq]
  | V6EchoReply e =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 129 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 129#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 129#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, hd8, hid, hseq]
  | V6Unknown kind code =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    have hne_val : ∀ v : U8, v = 1#u8 ∨ v = 2#u8 ∨ v = 3#u8 ∨ v = 4#u8 ∨ v = 128#u8 ∨ v = 129#u8 →
        kind ≠ v := by
      rintro v hv rfl
      have h1 : icmp.header_length .V6 kind = ok 8#usize := by
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      change (do
        let i ← icmp.header_length .V6 kind
        if i = 4#usize then ok (core.result.Result.Ok 4#usize)
        else ok (core.result.Result.Err icmp.Error.Type)) = ok (core.result.Result.Ok n) at hsl
      rw [h1] at hsl
      simp at hsl
    have hne : kind.val ≠ 1 ∧ kind.val ≠ 2 ∧ kind.val ≠ 3 ∧ kind.val ≠ 4 ∧
        kind.val ≠ 128 ∧ kind.val ≠ 129 :=
      ⟨fun h => hne_val 1#u8 (Or.inl rfl) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 2#u8 (Or.inr (Or.inl rfl)) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 3#u8 (Or.inr (Or.inr (Or.inl rfl))) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 4#u8 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 128#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 129#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (UScalar.eq_of_val_eq (by rw [h]; rfl))⟩
    simp [fieldsOf] at hnf
    have hlen4 : 4 ≤ o'.val.length := by omega
    have hnot4 : ¬ o'.val.length < 4 := by omega
    have hd4 : (wire o'.val).drop 4 = (wire out.val).drop 4 := by rw [← hnf]; exact hdrop_n
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, hne], by simp [icmpType, hb0, hne],
      by simp [icmpType, hb0, hne], by simp [icmpType, hb0, hne], by simp [icmpType, hb0, hne]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hne, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hne, hnot4, hd4]
      split_ifs <;> rfl

end IcmpWrite
