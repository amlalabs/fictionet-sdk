import StackProofs.Top.Glue.PollNetTraceDeviceChronologyFold
import StackProofs.Top.Glue.PollNetTraceUdpSentIpPosition
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinTurnPlaced

/-! # The device call of one transport turn, and the unit it gave to IP

One native `tcp_step` or `udp_step` from a reached state asks the device for room at most
once. `public_transport_turn_placed` is the step of the model that `public_tcp_step_law`
and `public_udp_step_law` give, with two things more, of that same run:
- the raw entries it adds to the list of a recording device, whatever the list held;
- the unit it gave to IP, if it sent one, and where that unit stands in the list of all
  units IP was given by the transports (`PublicModel.transportUnits`), and in the list of
  its own transport.

Only a step that sent gives IP a unit, and then exactly one. Positions are lengths of the
lists before the step. No octets are compared, so two turns with equal octets keep two
places, in both lists in the order they ran. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

section Place

variable {turn : layer.Turn} {went : iface.Went} {isIp : Bool} {now : time.Instant} {dev dev' : p.D}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {m next : PublicModel p}

/-- The two places of a turn that sent: its unit in IP's input, and its attempt, with the
write after it, in the raw list, which held `recorded` before. -/
theorem PublicTurnUnit.place {handed : PublicTransportUnit}
    (placed : PublicTurnUnit turn went calls m next (some handed))
    (order : PublicStepOrder p.driver now isIp dev went entries calls dev') (recorded : List (PublicDeviceEntry p.D)) :
    next.transportUnits[m.transportUnits.length]? = some handed ∧
      ∃ (op : GrantFrameOp p.D) (filled : p.D) (front : List U8) (padding : Nat),
        calls = [.wrote now (publicWriteOf isIp op)] ∧ op.devIn = dev ∧ op.devOut = dev' ∧
        (recorded ++ entries)[recorded.length]? =
          some (.asked now dev op.len (some op.grantBuf) (some op.writtenBuf) filled) ∧
        (recorded ++ entries)[recorded.length + 1]? = some (.sent filled dev') ∧
        op.emitted.val = front ++ handed.2 ++ List.replicate padding 0#u8 := by
  have went := placed.sent.mp rfl
  obtain ⟨_, _, front, padding, same, octets⟩ := placed.frame _ rfl
  refine ⟨by rw [placed.units]; simp, ?_⟩
  cases order with
  | idle none_ => rcases none_ with rfl | rfl <;> cases went
  | full _ _ => cases went
  | @sent _ _ _ _ written back _ _ _ _ _ =>
    cases List.singleton_injective same
    rw [publicWriteOf_operation] at octets
    exact ⟨_, back (some written), front, padding, rfl, rfl, rfl, by simp, by simp, octets⟩

/-- A later turn has later places, whatever octets the two wrote. -/
theorem PublicTurnUnit.before {handed : PublicTransportUnit}
    (placed : PublicTurnUnit turn went calls m next (some handed))
    (order : PublicStepOrder p.driver now isIp dev went entries calls dev') {m' : PublicModel p}
    (units : next.transportUnits <+: m'.transportUnits) {recorded recorded' : List (PublicDeviceEntry p.D)}
    (list : recorded ++ entries <+: recorded') :
    m.transportUnits.length < m'.transportUnits.length ∧ recorded.length + 1 < recorded'.length := by
  have shorter := units.length_le
  have longer := list.length_le
  rw [placed.units] at shorter
  have went := placed.sent.mp rfl
  cases order with
  | idle none_ => rcases none_ with rfl | rfl <;> cases went
  | full _ _ => cases went
  | sent _ _ _ _ _ =>
    simp only [Option.toList_some, List.length_append, List.length_cons, List.length_nil] at shorter longer
    omega

end Place

/-- One step of either transport, from any reached state: the step of the model, the raw
entries of this run on a recording device, and the unit IP was given. -/
theorem public_transport_turn_placed {before after : p.State} {m : PublicModel p} {turn : layer.Turn} {isIp : Bool}
    {now : time.Instant} {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) (ready : PublicTurnReady p before m) :
    ∃ entries calls unit, PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
      (∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
        (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went) ∧
      PublicPollRan p before after m
        (fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
        (fun next => PublicSynced p after next ∧ PublicTurnReady p after next ∧
          PublicTurnUnit turn went calls m next unit) := by
  obtain ⟨entries, calls, unit, order, all, ran⟩ :=
    at_.transport_turn_placed (public_ip_law p) (public_udp_lawful_since p) medium step synced ready
  exact ⟨entries, calls, unit, order, all, ran.weaken (fun _ h => h) fun _ _ _ ⟨a, b, c, _⟩ => ⟨a, b, c⟩⟩

#print axioms PublicTurnUnit.place
#print axioms PublicTurnUnit.before
#print axioms public_transport_turn_placed

end StackGlue.Poll
