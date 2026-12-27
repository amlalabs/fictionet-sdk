import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.LateRest
import StackProofs.Top.Accept.ResetSource
import StackProofs.Top.Accept.SpacedHeld
import StackProofs.Top.Accept.TcpLocalNonZero
import StackProofs.Top.Accept.WakeSpacedDatagram
import StackProofs.Top.Accept.WakeSpacedMessage4
import StackProofs.Top.Accept.WakeSpacedMessage6
import StackProofs.Top.Accept.WakeSpacedTcp4

/-! # A packet that waits because its next hop may not be asked for yet

It waits for one of its next hops as long as the stack rests, so `poll_at` names a time before each of them may be asked
for. `wakeSpacedMessage` reads the native wait of the first owed message. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin IpLayerWire LinkLayerState
open FictionetSpec.Ip (beNat)

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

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

private theorem wake_addressing (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun _ _ => step.addressing = before.ifaceState.cx.addressing := by
  have shown := c.ran.shown
  unfold WakeArm
  rw [shown.said]
  cases call with
  | pollAt _ _ _ ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    exact shown.addressing_eq
  | pollDelay _ _ _ ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    exact shown.addressing_eq
  | _ => trivial

theorem CallRan.wakeSpaced (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ who, (∃ hop, Wants codeOffsets s (r.and (recordsSeen seen items)) g step.addressing (msOf from_) hop who ∧
          NoRequestYet s (r.and (recordsSeen seen items)) (msOf from_) hop) →
        (∀ hop, Wants codeOffsets s (r.and (recordsSeen seen items)) g step.addressing (msOf from_) hop who →
          ¬ LinkWaits s (r.and (recordsSeen seen items)) hop) →
        ∀ t, msOf from_ < t →
          (∀ hop, Wants codeOffsets s (r.and (recordsSeen seen items)) g step.addressing (msOf from_) hop who →
            ¬ NoRequestYet s (r.and (recordsSeen seen items)) t hop) → Before from_ due (t + 1) := by
  have answered := c.before_or_rest
  have addressing := wake_addressing c
  have stood := c.stood
  unfold WakeArm at answered addressing ⊢
  split <;> simp only [*] at answered addressing <;> try trivial
  all_goals
    rw [answered.2]
    rcases answered.1 _ le_rfl with early | ⟨clock, atStart⟩
    · exact fun _ _ _ _ later _ => before_later early (by omega)
    rintro who ⟨hop, wants, -⟩ notAsked t later released
    refine (answered.1 t later.le).resolve_right fun ⟨_, rest⟩ => ?_
    have capped := at_rest_capped stood rest
    have free {other} wants := And.intro (notAsked other wants) (released other wants)
    have ends {path} := spaced_held_ends (path := path) (hop := hop) stood clock later rest
    cases wants with
    | syn d dialled source goes none_ =>
      exact ends (fun _ goes => free (.syn d dialled source goes none_)) source (dial_source stood dialled) goes
        (syn_held_at_rest stood atStart capped dialled none_)
    | segment nm may =>
      obtain ⟨_, _, _, named, reads, now_, took, ⟨mayGo, noTick, noHold⟩, source, goes, held⟩ :=
        segment_held_at_rest stood atStart capped may
      exact ends (fun _ goes => free
        (.segment nm ⟨_, _, _, named, reads, now_, took, mayGo, noTick, noHold, source, goes⟩)) source
        (connection_source stood ⟨_, _, _, named, reads, now_, took, rfl, mayGo⟩) goes held
    | reset st q others owed first source goes =>
      exact ends (fun _ goes => free (.reset st q others owed first source goes)) source
        (reset_source stood owed first) goes (reset_held_at_rest stood atStart capped owed first)
    | datagram slot x others first source goes =>
      have goes' := goes
      rw [addressing] at source goes'
      obtain ⟨_, waits, each⟩ := datagram_waits_at_rest stood capped first source goes'
      rw [← addressing] at source each
      exact spaced_wait_ends stood clock later rest
        (fun other goes => free (.datagram slot x others first source (each other goes))) waits

theorem CallRan.wakeSpacedMessage (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      IpNow s (r.and (recordsSeen seen items)) fun st => ∀ f rest, st.q.owed = f :: rest →
        NoRequestYet s (r.and (recordsSeen seen items)) (msOf from_) f.nextHop → ¬ LinkWaits s (r.and (recordsSeen seen items)) f.nextHop →
          ∀ t, msOf from_ < t → ¬ NoRequestYet s (r.and (recordsSeen seen items)) t f.nextHop → Before from_ due (t + 1) := by
  have answered := c.before_or_rest
  unfold WakeArm at answered ⊢
  split <;> simp only [*] at answered <;> try trivial
  all_goals
    rw [answered.2]
    rcases answered.1 _ le_rfl with early | ⟨clock, atStart⟩
    · obtain ⟨st, ran, _⟩ := StackAcceptJoin.ip_controlled c.stood.with_.reached c.stood.with_.records c.stood.with_.holds
      exact ⟨st, ran, fun _ _ _ _ _ _ later _ => before_later early (by omega)⟩
    · obtain ⟨wake, woke, _, st, ran, message⟩ := message_wait4 c.stood atStart
      refine ⟨st, ran, fun f more owed spaced notAsked t later released => ?_⟩
      by_cases four : f.nextHop.length = 4
      · obtain ⟨hop, named⟩ := ipv4_octets four
        obtain ⟨start, at_, waits⟩ := (message f more owed).2.1 hop named
        have asBytes : f.nextHop = bytes4 (core.num.U32.from_be_bytes hop) :=
          named.trans ((u32_from_be_bytes_wire hop).symm.trans (four_octets _))
        refine (answered.1 t later.le).resolve_right fun ⟨_, rest⟩ => ?_
        exact (message_wait4_at_rest c.stood (at_.symm ▸ clock) rest woke waits).elim
          (fun asks => notAsked (asBytes.symm ▸ asks)) (fun waits => released (asBytes.symm ▸ waits))
      · have ipv6 := spaced.octets.resolve_left four
        refine (answered.1 t later.le).resolve_right fun ⟨_, rest⟩ => ?_
        have ⟨saved, _, source⟩ := message f more owed
        exact (wakeSpacedMessage6 c.stood rest woke ipv6 saved (source ipv6)).elim notAsked released

end StackAccept
