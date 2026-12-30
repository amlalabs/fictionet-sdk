import DnsEngine.Lemmas.Responder.Finish.Emit
import DnsEngine.Lemmas.Responder.Writes.Elsewhere

/-! # A short reply in any buffer

A reply without records that has 512 octets at most is never cut. `finish` returns, and the reply is written whole, or it does not fit the
buffer and `finish` says how long it is (`finish_short`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {out out' : Slice U8} {outcome : responder.Outcome} {q : responder.read.Query} {reply : responder.write.Reply} {on : responder.Transport}

/-- The octets of `full` are at the front of `out'`, or `out` is too short for them and the outcome says how many they are. -/
inductive WholeOrNoRoom (full : Dns.Message) (out out' : Slice U8) : responder.Outcome → Prop
  | whole {length : Usize} (wrote : Wrote length out' full) : WholeOrNoRoom full out out' (.Reply length)
  | noRoom {length : Usize} (isLength : length.val = (Dns.Encode.message full).length) (over : out.length < length.val) :
      WholeOrNoRoom full out out' (.NoRoom length)

/-- There is a buffer that is as long as `out` and has room for every message. -/
theorem longer_buffer (short : out.length + 65600 ≤ Usize.max) :
    ∃ long : Slice U8, out.length ≤ long.length ∧ 65535 ≤ long.length ∧ long.length + 65600 ≤ Usize.max := by
  by_cases enough : 65535 ≤ out.length
  · exact ⟨out, le_rfl, enough, short⟩
  · have most : 65535 + 65600 ≤ Usize.max := by scalar_tac
    refine ⟨.from (List.replicate 65535 0#u8) (by simp only [List.length_replicate]; omega), ?_⟩
    simp only [Slice.length, Slice.from_val, List.length_replicate] at enough ⊢
    omega

theorem emit_noRoom {tc : Bool} {count size length : Usize}
    (run : responder.write.Server.emit MI s q reply tc count size out = ok (outcome, s', out')) (noRoom : outcome = .NoRoom length) :
    length = size := by
  cases (emit_effect MI s q reply tc count size out _ _ _).mp run with
  | unfit | refused => cases noRoom
  | @encoded _ _ _ _ _ _ _ _ _ _ _ done => cases done <;> simp_all

/-- `finish` on a reply without records, staged for the questions `qs`. -/
theorem finish_short (hlaw : DnsResponderArena.MemoryLawful MI) (asNeeded : s.truncate = .AsNeeded) {qs : List Dns.Question}
    (staged : PreStaged MI s reply qs [] [] []) (rcode : reply.rcode.val ≤ 16) {full : Dns.Message}
    (isFull : full = DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 q.id.val ++
      Dns.beBytes 2 (flagsAT q.flags.val reply.rcode.val reply.aa false))) qs [] [] (optFor s.config.udp_payload q reply) [])
    (fits : Dns.Wire.MessageFits full) (rules : Dns.SenderRules full) (few : (Dns.Encode.message full).length ≤ 512)
    (short : out.length + 65600 ≤ Usize.max) :
    ∃ outcome s' out', responder.write.Server.finish MI s q reply on out = ok (outcome, s', out') ∧ WholeOrNoRoom full out out' outcome := by
  have none_ : 0 = reply.glue.val ∧ 0 = reply.extra.val := by
    obtain ⟨_, _, at_⟩ := staged
    have := at_.additional_len
    simp only [List.length_nil] at this
    omega
  obtain ⟨stage, sections, placed, ready⟩ := opt_staged MI s q reply qs [] [] [] hlaw staged rcode
  let s1 : responder.Server M Z R B O S X := { s with arenas := { s.arenas with stage, sections } }
  let reply1 : responder.write.Reply := { reply with staged := placed }
  obtain ⟨room, limit, enough⟩ := DnsResponderError.limit_ge on q s.config.udp_payload s.config.udp_reply_bytes
  have whole {buffer : Slice U8} := sized_whole MI (s := s1) (rp := reply1) (glue := []) (extra := []) (out := buffer) isFull ready.staged none_.1 none_.2
    fits rules (few.trans enough)
  have finishes {outcome s' out out'} := ready.finish (outcome := outcome) (s' := s') (out := out) (out' := out')
    ((room_effect ..).mpr (.asNeeded asNeeded limit))
  obtain ⟨long, longer, most, short'⟩ := longer_buffer short
  obtain ⟨length, _, _, sized, -, isLength, octets⟩ := whole (buffer := long) (by omega) short'
  obtain ⟨outcome, s', out', run, -⟩ := finish_elsewhere (other := out) (fun _ is => by cases is) (finishes.mpr sized)
  refine ⟨_, _, _, run, ?_⟩
  by_cases noRoom : ∃ length, outcome = .NoRoom length
  · obtain ⟨length, rfl⟩ := noRoom
    -- The reply fits the transport, so its whole length is what `finish` measured.
    have isLength : length.val = (Dns.Encode.message full).length := by
      obtain ⟨sizes⟩ := tail_sizes MI s1 reply1 (Dns.decodeHeader (Dns.beBytes 2 q.id.val ++
        Dns.beBytes 2 (flagsAT q.flags.val reply.rcode.val reply.aa false))) qs [] [] _ [] [] ready.staged none_.1 none_.2
      have measured {head count size : Usize} (is : Measured MI s1 reply1 head count size) :
          (core.num.Usize.saturating_add head size).val = (Dns.Encode.message full).length ∧ core.num.Usize.saturating_add head size ≤ room := by
        obtain ⟨head_, count_, size_⟩ := is
        rw [sizes.head_ok, ok.injEq] at head_
        rw [sizes.recs_ok, ok.injEq] at count_
        subst head_ count_
        rw [sizes.full_sec_ok, ok.injEq] at size_
        subst size_
        have value : (core.num.Usize.saturating_add sizes.head_len sizes.full_sec).val = (Dns.Encode.message full).length := by
          rw [sat_val, sizes.full_len_eq, isFull]
          exact min_eq_right (by rw [isFull] at few; exact few.trans (by scalar_tac))
        exact ⟨value, (UScalar.le_equiv _ _).mpr (value ▸ few.trans enough)⟩
      cases finishes.mp run with
      | whole is _ emit => rw [emit_noRoom emit rfl]; exact (measured is).1
      | required is over | truncated is over => exact absurd (measured is).2 over
    refine .noRoom isLength (isLength ▸ not_le.mp fun inOut => ?_)
    obtain ⟨_, _, _, sized, -⟩ := whole inOut short
    have finished := finishes.mpr sized
    simp [run] at finished
  · obtain ⟨_, _, _, again, same⟩ := finish_elsewhere (other := long) (fun length is => noRoom ⟨length, is⟩) run
    obtain ⟨rfl, rfl, sent⟩ := same longer
    have finished := finishes.mpr sized
    rw [again, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at finished
    obtain ⟨rfl, -, rfl⟩ := finished
    exact .whole ⟨isLength, (sent length rfl).symm.trans octets⟩

end DnsResponderWrites
