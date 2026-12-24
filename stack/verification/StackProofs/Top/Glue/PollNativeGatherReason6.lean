import StackProofs.Acceptance.ControlArrivals
import StackProofs.Top.Glue.PollNativeEchoReply6
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeCompletedSilence6
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollNativeSweptGather6

/-! # Why gathering IPv6 fragments goes as it does

What `v6.gather` has checked when it drops a fragment, keeps one, or ends a reassembly, at each event of a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The packet is a fragment that `v6.gather` drops for its own sake. -/
def DroppedFragment6 (cfg : HostConfig) (q : Whole.State) (p : FictionetSpec.Ip.Bytes) : Prop :=
  ∃ position field, walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field ∧
    Queueable cfg p (limit6 p) position ∧ DroppedFirst6 cfg q p position

/-- What the native end of a reassembly at `t` leaves to say: why it is dropped or ends in silence, how the message for an
error goes and which error it is, and what became of an Echo Reply. -/
def EndSaid6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r6 : List routes.Route6) (g4 : List U32)
    (g6 : List U128) (redirect : Option (U32 × U32 × U8 × U32)) (t : Nat) (wide : HostConfig) (q : Whole.State)
    (sg6 : Option U128) : Whole.Ev → Prop
  | .dropReasm6 k => ∃ r, (k, r) ∈ q.reasm ∧ ReasmDrop6 wide q r
  | .completeReasm6 _ full _ .none => SilentEnd6 wide q.loopback full
  | .completeReasmReject6 _ _ full _ e owe => Refused6 wide full e ∧
      ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 redirect t sg6 f
  | .completeReasmIcmp6 _ _ full _ _ (.reply _) owe => ∀ position, Accepted6 wide full 58 position → q.aged = t ∧
      EchoReply6 c e4 e6 r6 g4 g6 redirect t (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, destination6 full, source6 full, 0⟩))
        full position sg6 owe
  | .completeReasmIcmp6 _ _ full _ _ .discard _ => ∀ position, Accepted6 wide full 58 position → EchoAt6 full position →
      NoEchoReply6 c e4 e6 g4 g6 full
  | _ => True

/-- The message `f` is IPv6 and goes to a first hop of its own path at `now`. -/
def GoesByRoute6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : Whole.State)
    (now : Nat) (f : StackBoundary.Frame) : Prop :=
  byteAt f.bytes 0 / 16 = 6 ∧ OrderedFirstHopWithStatic cfg r4 r6 q.paths now (Whole.key6 f.bytes) f.nextHop

/-- What the code has checked before the event of the rules, and what became of its message, for the events of
gathering. A slot holds 1460 octets where IPv6 runs, and a host on a smaller link takes only packets to groups.
With static routes to IPv6 networks, a message goes by the rules when the host has
no IPv6 route from elsewhere. -/
def GatherReason6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : Whole.State) :
    Whole.Ev → Prop
  | .recv6 p _ .none => DroppedFragment6 cfg q p ∧ (1280 ≤ cfg.mtu6 → 1460 ≤ room6 cfg q) ∧
      (cfg.mtu6 < 1280 → multicast6 (destination6 p) = true)
  | .frag6 _ p _ position _ => Kept6 cfg q p position
  | .dropReasm6 k => ∃ r, (k, r) ∈ q.reasm ∧ IpLayerAcceptance.Runs.ReasmDrop6 cfg q r
  | .completeReasmReject6 now _ full _ e owe => Refused6 cfg full e ∧
      (IpNativeStaticRoutes6Clean r6 q.paths → ∀ f, owe = some f → GoesByRoute6 cfg r4 r6 q now f)
  | .completeReasmIcmp6 _ _ full _ _ _ owe => EchoRequest6 cfg full →
      IpNativeStaticRoutes6Clean r6 q.paths → (∀ f ∈ owe, GoesByRoute6 cfg r4 r6 q q.aged f) ∧
        (owe = [] ↔ EchoDrop6 cfg q (∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths q.aged
            ⟨true, destination6 full, source6 full, 0⟩ hop)
          (min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) ⟨true, destination6 full, source6 full, 0⟩)) full)
  | .dropFull6 now _ _ => q.aged ≤ now
  | .completeReasm6 _ full _ .none => SilentEnd6 cfg q.loopback full
  | .completeReasm6 .. => True
  | _ => False

/-- The same of an event of IP's record, for the host with the address taken in. -/
def GatherReasonAt6 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev, StackAccept.wholeEvent e = some ev →
    GatherReason6 (hostConfigTaking (st.hostConfig c₀) (StackAccept.takenIn e)) st.routes4 st.routes6 st.q ev

end StackGlue.Poll
