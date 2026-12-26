import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.LateRest
import StackProofs.Top.Accept.WakeSpacedMessage4

/-! # OPEN: a packet that waits because its next hop may not be asked for yet

NOT PROVED. `wakeSpaced` and `wakeSpacedMessage` are the fields `spaced` and `spacedMessage` of `WakesFor` for one call of a
program: the answer to a question for the next poll is no later than the first millisecond at which a request for the hop may
go. The first owed IPv4 message is covered by the native wait at rest.

They wait for the reading of a hop that has no place in Link's table: Link's next work is then no later than the time a place
is free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept StackAcceptJoin IpLayerWire LinkLayerState
open FictionetSpec.Ip (beNat)

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem wakeSpaced (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ hop who, Wants codeOffsets s (r.and (recordsSeen seen items)) g step.addressing (msOf from_) hop who →
        NoRequestYet s (r.and (recordsSeen seen items)) (msOf from_) hop → ¬ LinkWaits s (r.and (recordsSeen seen items)) hop →
        ∀ t, msOf from_ < t → ¬ NoRequestYet s (r.and (recordsSeen seen items)) t hop → Before from_ due (t + 1) := sorry

private theorem wakeSpacedMessage6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ st, ControlRun s.ip (ipStart s) r.ipLog st → ∀ f rest, st.q.owed = f :: rest →
        f.nextHop.length = 16 →
        NoRequestYet s r (msOf from_) f.nextHop → ¬ LinkWaits s r f.nextHop →
        ∀ t, msOf from_ < t → ¬ NoRequestYet s r t f.nextHop → Before from_ due (t + 1) := sorry

private theorem before_later {from_ : Int} {due : Option Int} {t u : Nat}
    (early : Before from_ due t) (later : t ≤ u) : Before from_ due u := by
  obtain ⟨at_, rfl, early⟩ := early
  refine ⟨at_, rfl, ?_⟩
  split at early <;> split <;> omega

private theorem ipv4_octets {octets : List UInt8} (four : octets.length = 4) :
    ∃ hop : Std.Array U8 4#usize, octets = addrOf (.V4 hop) := by
  let address := U32.ofNatCore (beNat octets 0 4) (beNat_lt octets 0 4)
  refine ⟨core.num.U32.to_be_bytes address, ?_⟩
  have value : address.val = beNat octets 0 4 := UScalar.ofNatCore_val_eq _
  rw [(addrOf_v4 address).2, value]
  exact (beNat_of_wire_length octets 4 four).symm

theorem wakeSpacedMessage (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      IpNow s (r.and (recordsSeen seen items)) fun st => ∀ f rest, st.q.owed = f :: rest →
        NoRequestYet s (r.and (recordsSeen seen items)) (msOf from_) f.nextHop → ¬ LinkWaits s (r.and (recordsSeen seen items)) f.nextHop →
          ∀ t, msOf from_ < t → ¬ NoRequestYet s (r.and (recordsSeen seen items)) t f.nextHop → Before from_ due (t + 1) := by
  have answered := c.before_or_rest
  have six := wakeSpacedMessage6 c
  unfold WakeArm at answered six ⊢
  split <;> simp only [*] at answered six <;> try trivial
  all_goals
    rw [answered.2]
    rcases answered.1 _ le_rfl with early | ⟨clock, atStart⟩
    · obtain ⟨st, ran, _⟩ := StackAcceptJoin.ip_controlled c.stood.with_.reached c.stood.with_.records c.stood.with_.holds
      exact ⟨st, ran, fun _ _ _ _ _ _ later _ => before_later early (by omega)⟩
    · obtain ⟨wake, woke, _, st, ran, message⟩ := message_wait4 c.stood atStart
      refine ⟨st, ran, fun f more owed spaced notAsked t later released => ?_⟩
      by_cases four : f.nextHop.length = 4
      · obtain ⟨hop, named⟩ := ipv4_octets four
        obtain ⟨start, at_, waits⟩ := message f more owed hop named
        have asBytes : f.nextHop = bytes4 (core.num.U32.from_be_bytes hop) :=
          named.trans ((u32_from_be_bytes_wire hop).symm.trans (four_octets _))
        refine (answered.1 t later.le).resolve_right fun ⟨_, rest⟩ => ?_
        exact (message_wait4_at_rest c.stood (at_.symm ▸ clock) rest woke waits).elim
          (fun asks => notAsked (asBytes.symm ▸ asks)) (fun waits => released (asBytes.symm ▸ waits))
      · have ipv6 : f.nextHop.length = 16 := by
          rcases spaced.resolve_left (four ∘ And.left) with ⟨_, _, _, ⟨a, named, _⟩ | ⟨a, named, _⟩⟩ <;> rw [← named, Vector.length_toList]
        exact six st ran f more owed ipv6 spaced notAsked t later released

end StackAccept.FinalOpen
