import LinkLayer.Top.BareQuiet
import IpLayer.Top.PutOffReady
import StackProofs.Effect.Tx.NeedsIpDrain
import StackProofs.Top.Glue.PollEgressIpOwesFirstSend
import StackProofs.Top.Glue.PollRankLowerIp

/-! # What a lower step prepares on bare IP

Link offers nothing of its own there and makes nothing wait, so the step is the first message IP owes. IP drops a
message only when Link says it never goes, which it says of no IPv4 one within the device's MTU. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop IpLayerWire FictionetSpec.Ip LinkLayerForm
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {rest : List StackBoundary.Frame} {s ready : stackOn! lm im}

/-- An ICMPv4 message to an IPv4 first hop, within the device's MTU. -/
structure Icmp4Fits (mtu : Nat) (f : StackBoundary.Frame) : Prop where
  four : byteAt f.bytes 0 / 16 = 4
  icmp : byteAt f.bytes 9 = 1
  hop : f.nextHop.length = 4
  fits : f.bytes.length ≤ mtu

/-- A stack on bare IP that owes the messages `rest`, and whose link has no notice for IP. -/
structure BareOwes (rest : List StackBoundary.Frame) (s : stackOn! lm im) : Prop where
  link : BareQuiet s.link
  silent : s.link.owed_up_len = 0#usize
  ip : IpOwesFirst rest s.ip
  fits : ∀ f ∈ rest, Icmp4Fits s.link.device_mtu.val f

theorem BareOwes.four (bare : BareOwes rest s) : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6 := fun f here => by
  rw [(bare.fits f here).four]; decide

/-- The step sends what IP offers, and nothing is before it or behind it. -/
def SendsFront (ready : stackOn! lm im) (step : tx.LowerStep) : Prop :=
  ∃ plan head, step = .Ip plan ∧ Offered (ipMem im) ready.ip.host head ∧
    plan.link_len.val = 0 ∧ plan.total = head.len ∧ plan.frame_len = head.len

private theorem BareOwes.prepareLink {next : Option tx.LinkPlan} (bare : BareOwes rest s)
    (ran : tx.Stack.prepare_link lm.mem im.mem s = ok (next, ready)) :
    next = none ∧ BareOwes rest ready ∧ ready.ip = s.ip ∧ ready.last_now = s.last_now := by
  unfold tx.Stack.prepare_link at ran
  obtain ⟨⟨_, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨rfl, quiet, mtu, up⟩ := bare.link.prepare prepared
  obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨link, ip, now⟩ := StackEffect.sync_link_due_frame synced
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, ⟨link ▸ quiet, by rw [link, up]; exact bare.silent, ip ▸ bare.ip, by rw [link, mtu]; exact bare.fits⟩, ip, now⟩

private theorem BareOwes.prepareIp {step : Option tx.LowerStep} (bare : BareOwes rest s) (reached : IpReached s.ip s.last_now)
    (ran : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (step, ready)) :
    BareOwes rest ready ∧ ((step = none ∧ rest = []) ∨ ∃ plan, step = some plan ∧ SendsFront ready plan) := by
  unfold tx.Stack.prepare_lower_ip at ran
  obtain ⟨⟨_, _⟩, asked, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  rw [StackEffect.Tx.prepare_ip_eq] at asked
  obtain ⟨⟨offer, ip⟩, prepared, asked⟩ := Library.bind_ok_inv asked
  simp only [uncurry_apply_pair] at asked
  obtain ⟨⟨_, _, _, at_⟩, -⟩ := reached
  have first := bare.ip.prepare bare.four at_ prepared
  cases offer with
  | none =>
    cases Library.ok_inj asked
    cases Library.ok_inj ran
    exact ⟨⟨bare.link, bare.silent, first, bare.fits⟩, .inl ⟨rfl, first.empty (congrArg UScalar.val (first.waits.owes_none first.clock prepared).2)⟩⟩
  | some head =>
    obtain ⟨⟨sending, _⟩, header, asked⟩ := Library.bind_ok_inv asked
    obtain ⟨rfl, answer⟩ := bare.link.header header
    simp only [uncurry_apply_pair] at asked
    obtain ⟨⟨_, _⟩, answered, asked⟩ := Library.bind_ok_inv asked
    simp only [uncurry_apply_pair] at asked
    obtain ⟨_, synced, asked⟩ := Library.bind_ok_inv asked
    obtain ⟨link, sameIp, _⟩ := StackEffect.sync_link_due_frame synced
    cases Library.ok_inj asked
    rcases answer with ⟨why, rfl, never⟩ | rfl
    · obtain ⟨_, dropped, answered⟩ := Library.bind_ok_inv answered
      cases Library.ok_inj answered
      obtain ⟨f, left, one, asked⟩ := first.offered (.of_prepare prepared)
      obtain ⟨_, _, one', kept⟩ := first.unsent (now := s.last_now) (why := why) (.of_prepare prepared) dropped
      obtain rfl : rest = [] := by
        rcases one with rfl | ⟨rfl, _⟩
        · have fits := bare.fits f (List.mem_cons_self ..)
          cases four : head.requested.next_hop with
          | V4 a => have := never a four; have := fits.fits; have := asked.bytes; omega
          | V6 a => have := fits.hop; rw [← asked.hop, four] at this; simp [addrOf] at this
        · rfl
      obtain ⟨rfl, -, -⟩ | ⟨-, rfl, -⟩ := one'
      obtain ⟨⟨_, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair, bind_ok] at ran
      obtain ⟨rfl, bare', -⟩ := BareOwes.prepareLink (rest := []) ⟨link ▸ bare.link, link ▸ bare.silent, sameIp ▸ kept, nofun⟩ drained
      cases Library.ok_inj ran
      exact ⟨bare', .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨total, sum, answered⟩ := Library.bind_ok_inv answered
      obtain rfl : total = head.len := by
        obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := head.len) (by scalar_tac))
        cases Library.ok_inj (sum.symm.trans run)
        exact UScalar.eq_of_val_eq (by simpa using value)
      have least : ¬ head.len < 0#usize := by scalar_tac
      simp only [least, ↓reduceIte, bind_ok] at answered
      cases Library.ok_inj answered
      cases Library.ok_inj ran
      exact ⟨⟨link ▸ bare.link, link ▸ bare.silent, sameIp ▸ first, by rw [link]; exact bare.fits⟩,
        .inr ⟨_, rfl, _, head, rfl, by rw [sameIp]; exact .of_prepare prepared, rfl, rfl, rfl⟩⟩

/-- **The preparation of a lower step on bare IP.** -/
theorem BareOwes.prepareLower {step : Option tx.LowerStep} (bare : BareOwes rest s) (reached : IpReached s.ip s.last_now)
    (ran : tx.Stack.prepare_lower lm.mem im.mem s = ok (step, ready)) :
    BareOwes rest ready ∧ ((step = none ∧ rest = []) ∨ ∃ plan, step = some plan ∧ SendsFront ready plan) := by
  have behind {s : stackOn! lm im} {due : Bool} (bare : BareOwes rest s)
      (reached : IpReached s.ip s.last_now) (asked : tx.Stack.needs_ip_drain lm.mem im.mem s = ok due)
      (ran : (if due then tx.Stack.prepare_lower_ip lm.mem im.mem s else do
        let host ← fictionet_layer_ip.Host.path_mtu_clock (ipMem im) s.ip.host s.last_now
        ok (none, { s with ip := { s.ip with host } })) = ok (step, ready)) :
      BareOwes rest ready ∧ ((step = none ∧ rest = []) ∨ ∃ plan, step = some plan ∧ SendsFront ready plan) := by
    cases due with
    | true => exact bare.prepareIp reached (by simpa using ran)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨_, clocked, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      refine ⟨⟨bare.link, bare.silent, bare.ip.with_host (mtu_clock_moves_clock clocked), bare.fits⟩,
          .inl ⟨rfl, bare.ip.empty ?_⟩⟩
      rw [StackEffect.Tx.needs_ip_drain_eq] at asked
      obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
      have none_ := Library.ok_inj asked
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at none_
      have bits := congrArg UScalar.val none_.1.1
      simp only [UScalar.val_or] at bits
      exact (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp bits).1).1).2
  unfold tx.Stack.prepare_lower at ran
  obtain ⟨links, _, ran⟩ := Library.bind_ok_inv ran
  cases links with
  | true =>
    simp only [↓reduceIte] at ran
    unfold tx.Stack.prepare_lower_link at ran
    obtain ⟨⟨_, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, bare, ip, now⟩ := bare.prepareLink drained
    obtain ⟨_, asked, ran⟩ := Library.bind_ok_inv ran
    exact behind bare (by rw [ip, now]; exact reached) asked ran
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨link, advanced, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨quiet, mtu, up⟩ := bare.link.advance advanced
    obtain ⟨_, asked, ran⟩ := Library.bind_ok_inv ran
    exact behind (s := { s with link }) ⟨quiet, up.trans bare.silent, bare.ip, by rw [mtu]; exact bare.fits⟩ reached asked ran

end StackGlue.Poll
