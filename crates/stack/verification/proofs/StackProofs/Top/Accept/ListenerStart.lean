import StackProofs.Top.Accept.ListenerAlong

/-! # Where a call on a listener starts

A program that sets the receive limit it has changes nothing. So what stands before a call on a listener stands as it would after
that one (`Stands.same_limit`), and with it what a call shows that no layer had a part in. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss : p.Sockets} {g : Program} {r : Records} {step : Step}

/-- Setting the receive limit puts nothing on record. -/
private theorem _root_.StackGlue.Poll.PublicCall.Saw.limit_silent {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {limit : Usize} (saw : call.Saw m next seen)
    (said : shownBy call = .receiveLimit limit) (read : UdpItemsOf (PublicObservation.udps seen) items) :
    recordsSeen seen items = {} := by
  cases saw with
  | nothing | receiveLimit =>
    obtain rfl := no_items read rfl
    rfl
  | taken => cases said
  | poll _ other | tcp _ _ other | udp _ _ _ other | made _ _ _ _ other | setting _ _ _ _ other =>
    cases call <;> first | (cases other; done) | cases said

/-- What stands, stands after a call that sets the limit there is, and that call is right about it. -/
theorem Stands.same_limit (stands : Stands codeOffsets s n i ss g r) (at_ : AtInterface i step) :
    Stands codeOffsets s n i ss (g.heard {} step g.tcpNow) r ∧ ∃ part, part.call = .receiveLimit g.limit ∧
      part.now = step.now ∧ part.addressing = step.addressing ∧ CallShows codeOffsets s g g r {} part g.tcpNow := by
  have limit : g.limit = i.stack.link.receive_limit := stands.choose_spec.choose_spec.with_.settings.limit
  obtain ⟨_, _, seen, _, _, items, part, told, c, tells, placed⟩ := stands.call_ran (driver := p.driver) (device := stands.choose)
    (left := stands.choose) (.setReceiveLimit g.limit i (limit ▸ interface_set_receive_limit_kept i)) rfl
  have shown := c.ran.shown
  have nothing_ := c.saw.limit_silent rfl c.items
  obtain rfl : told = g := tells.2.2 (by rw [shown.said]; rfl)
  have shows := c.callShows (c.recordsTold tells) tells
  have after_ := c.stands rfl tells placed stands.choose
  obtain ⟨_, -, -, read, -, wrote⟩ := shown.device
  have same : AtInterface i part := shown.atInterface
  rw [nothing_, Records.and_nothing, Program.after_heard (.inr shown.said) read wrote rfl, Program.heard_at_interface at_ same,
    CallRan.tcpNow, shown.said] at after_
  rw [nothing_, CallRan.tcpNow, shown.said] at shows
  obtain ⟨⟨_, clock, now_⟩, addressing⟩ := at_
  obtain ⟨⟨_, clock', now'⟩, addressing'⟩ := same
  cases Library.ok_inj (clock.symm.trans clock')
  exact ⟨after_, part, shown.said, now'.trans now_.symm, Library.ok_inj (addressing'.symm.trans addressing), shows⟩

/-- **Where it starts.** -/
theorem ListenerAlong.start (stands : Stands codeOffsets s n i ss g r) (at_ : AtInterface i step) :
    ListenerAlong s n i g r step ss g {} where
  stands := by simpa [Records.and_nothing] using (stands.same_limit at_).1
  hold := by simpa [Records.and_nothing] using stands.recordsHold
  onlyTcp := rfl
  calls := fun _ here => nomatch here
  clock := by
    obtain ⟨_, _, said, -, -, shows⟩ := stands.same_limit at_
    have clock := shows.tcp
    rw [said] at clock
    exact clock

end StackAccept
