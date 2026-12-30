import Endpoints
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Cookie.Validate
import TcpLayer.Effect.Cookie.Encode
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Effect.Cookie.SentAt

/-!
# `open_cookie_listener` always answers

`take_general` runs `open_cookie_listener` on the row it found before the row
takes the segment. Every call it makes answers on any host whose buffers are
lawful: the keyed hash (`encode`, `validate`), `cookie_of`, `accept_syn` on
the rebuilt <SYN>, `room` of a row holding nothing yet, `seat_iss` at
SEG.ACK-1 (no urgent data on a row that has sent nothing) and ISS + 1.

`open_cookie_listener_total`: on a host with lawful storage, at every MTU
the general path passes (a cookie is then seated at the MTU `confirmMtu`
names), the confirm hook answers some host.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieConfirmTotal

open TcpEffect TcpEffect.Cookie TcpLayerTopInv

theorem encode_total (codec : cookie.CookieCodec) (ends : conn.Ends) (isn : U32) (e : U64)
    (b : U32) : ∃ tok, cookie.CookieCodec.encode codec ends isn e b = ok tok := by
  rw [TcpEffect.Cookie.encode_eq]
  obtain ⟨⟨k0, k1⟩, hk⟩ := EndpointsProofs.siphash_fold_key_total codec.key
  obtain ⟨v, hv⟩ := EndpointsProofs.siphash24_total k0 k1 (messageSlice ends isn e b)
  rw [hk, Library.bind_ok_pair, hv, bind_ok]
  exact ⟨_, rfl⟩

theorem validate_total (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn token : U32)
    (now : U64) : ∃ r, cookie.CookieCodec.validate codec ends peerIsn token now = ok r := by
  obtain ⟨current, encode⟩ := encode_total codec ends peerIsn (epochOf now) (bucketBits token)
  by_cases same : token = current
  · exact ⟨_, (validate_effect codec ends peerIsn token now _).mpr (.thisEpoch encode same)⟩
  by_cases first : epochOf now = 0#u64
  · exact ⟨_, (validate_effect codec ends peerIsn token now _).mpr (.firstEpoch encode same first)⟩
  have pos : 1 ≤ (epochOf now).val := by
    rcases Nat.eq_zero_or_pos (epochOf now).val with z | p
    · exact absurd (UScalar.eq_of_val_eq (by rw [z]; rfl)) first
    · exact p
  obtain ⟨before, back, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.sub_spec (x := epochOf now) (y := 1#u64) (by scalar_tac))
  obtain ⟨earlier, encodeBefore⟩ := encode_total codec ends peerIsn before (bucketBits token)
  by_cases sameBefore : token = earlier
  · exact ⟨_, (validate_effect codec ends peerIsn token now _).mpr
      (.previousEpoch encode same first back encodeBefore sameBefore)⟩
  · exact ⟨_, (validate_effect codec ends peerIsn token now _).mpr
      (.neither encode same first back encodeBefore sameBefore)⟩

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem cookie_of_total (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (seg : arrive.Seg) (now : U64) :
    ∃ r, cookie.Tcp.cookie_of mem s ends seg now = ok r := by
  cases sent : s.cookieSentAt with
  | none => exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr (.noCookieSent sent)⟩
  | some sentAt =>
    by_cases flags : ackOnly seg = arrive.ACK
    · by_cases old : 120000#u64 ≤ cookieAge now sentAt
      · exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr (.tooOld sent flags old)⟩
      · have fresh : cookieAge now sentAt < 120000#u64 := by
          unfold cookieAge at old ⊢; scalar_tac
        cases keyed : s.cookies with
        | none => exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr (.noKey sent flags fresh keyed)⟩
        | some codec =>
          obtain ⟨r1, validate1⟩ := validate_total codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
            (core.num.U32.wrapping_sub seg.ack 1#u32) now
          cases r1 with
          | some mss =>
            exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr
              (.validated sent flags fresh keyed validate1)⟩
          | none =>
            obtain ⟨r2, validate2⟩ := validate_total codec ends seg.seq
              (core.num.U32.wrapping_sub seg.ack 1#u32) now
            cases r2 with
            | some mss =>
              exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr
                (.probed sent flags fresh keyed validate1 validate2)⟩
            | none =>
              exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr
                (.invalid sent flags fresh keyed validate1 validate2)⟩
    · exact ⟨_, (cookie_of_effect mem s ends seg now _).mpr (.wrongFlags sent flags)⟩

/-- `open_cookie_listener`, as the general path calls it at `mtu`, answers
some host whenever the host's storage is lawful. -/
theorem open_cookie_listener_total (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (syns : Syns) (now : U64) (mtu : U32) :
    ∃ s3, fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok s3 := by
  cases key : s.cookies with
  | none => exact ⟨s, open_cookie_listener_of_run mem (.noKey key)⟩
  | some codec =>
    by_cases bits : confirmBits sg.flags = arrive.ACK
    swap
    · exact ⟨s, open_cookie_listener_of_run mem (.flags key bits)⟩
    obtain ⟨o, back, read, write⟩ := laws.rows.1 s.rows at_
    cases o with
    | none => exact ⟨s, open_cookie_listener_of_run mem (.noRow key bits read)⟩
    | some row =>
      by_cases state : row.incarnation.state = .Listen
      swap
      · exact ⟨s, open_cookie_listener_of_run mem (.notListen key bits read state)⟩
      have readEnds : ∃ ends, ends_of network decoded.fields.source_port
          decoded.fields.destination_port = ok ends := by
        simp only [TcpEffect.ends_of_eq]
        cases network <;> exact ⟨_, rfl⟩
      obtain ⟨ends, readEnds⟩ := readEnds
      obtain ⟨r, cookie⟩ := cookie_of_total mem s ends sg now
      cases r with
      | none => exact ⟨s, open_cookie_listener_of_run mem (.noCookie key bits read state readEnds cookie)⟩
      | some p =>
        rcases p with ⟨peerMss, peerIsn⟩
        by_cases route : deviceMss ends.network (confirmMtu s mtu) = 0#u64
        · exact ⟨s, open_cookie_listener_of_run mem
            (.noRoute key bits read state readEnds cookie route)⟩
        obtain ⟨ignored, readIgnored⟩ := TcpLayerHost.syn_ignored_at_total syns network
        cases ignored
        case true =>
          exact ⟨s, open_cookie_listener_of_run mem
            (.synIgnored key bits read state readEnds cookie route (.inl readIgnored))⟩
        by_cases mapped : mappedOf network = true
        · exact ⟨s, open_cookie_listener_of_run mem
            (.synIgnored key bits read state readEnds cookie route (.inr ⟨readIgnored, mapped⟩))⟩
        obtain ⟨accepted, ⟨acc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
            -, -, -, rbl, -⟩, -, cold, -⟩ :=
          TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpLayerTopInv.bufLaw laws) row (some peerMss)
            none fictionet_proto_tcp.segment.Permitted.No (rebuiltSynSeg sg peerIsn) ends now (confirmMtu s mtu)
        obtain ⟨held, heldOk, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.sub_spec (x := Slice.len ((TcpLayerTopInv.bufLaw laws).view
            (cookieEdged accepted).recv_buffer.storage)) (y := (cookieEdged accepted).recv_buffer.len)
            (by have z : (cookieEdged accepted).recv_buffer.len = 0#usize := rbl
                rw [z]; simp))
        have room : conn.Conn.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (cookieEdged accepted) =
              ok (UScalar.cast .U64 held) := by
          rw [conn.Conn.room_eq, TcpEffect.room_lawful (TcpLayerTopInv.bufLaw laws), heldOk, bind_ok]
        have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
        have hfrom := TcpLayerTopHandshakeConnOps.fromU64U32_val (core.num.U32.wrapping_sub sg.ack 1#u32)
        obtain ⟨start, add, hstart⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.add_spec (x := seq.CYCLE)
            (y := core.convert.num.FromU64U32.from (core.num.U32.wrapping_sub sg.ack 1#u32))
            (by scalar_tac))
        have quiet : (cookieAnnounced accepted
            (cookieAckOwed accepted (UScalar.cast .U64 held))).incarnation.send_cold.urgent_active =
              false := by
          show accepted.incarnation.send_cold.urgent_active = false
          have h := congrArg conn.SendCold.urgent_active cold
          rw [conn.SendCold.EMPTY_eq] at h
          exact h
        have seatIss := TcpEffect.seat_iss_of_run mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst (SeatIssRun.quiet add quiet)
        obtain ⟨sent, synAckEnd, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.add_spec (x := (TcpEffect.seated (cookieAnnounced accepted
            (cookieAckOwed accepted (UScalar.cast .U64 held))) start).incarnation.send.iss)
            (y := 1#u64) (by show start.val + 1 ≤ _; scalar_tac))
        exact ⟨_, open_cookie_listener_of_run mem
          (.seated key bits read state readEnds cookie route
            ⟨readIgnored, Bool.eq_false_of_not_eq_true mapped⟩ write acc room seatIss synAckEnd)⟩

end TcpLayerCookieConfirmTotal
