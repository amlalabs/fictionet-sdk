import StackProofs.Acceptance.ProgramTrace
import StackProofs.Top.Accept.TcpFits
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # Every listener a program holds is minted

A program gets a listener from `listen`, and `accept` and `set_listener_options` change the one it hands them; no other call
writes one, and a copy is the same value. So the premise `ListenerMinted` of the calls on a listener asks nothing of a program
(`listener_minted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {I : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Listening" => sockets.listener.Listening

namespace ListenerNames

variable (names : ListenerNames tcp udp (·.tag ≠ 0#u64) I)
include names

theorem fill_minted {ss ss' : Socks} {listener kept : Listening} (run : FillRun tcp udp ss listener ss' kept) (start : I ss)
    (minted : ListenerMinted listener) : ListenerMinted kept := by
  induction run with
  | whole | refused => exact minted
  | @socket _ _ _ _ listener _ _ _ _ fresh link _ _ ih =>
    obtain ⟨added, new⟩ := names.fresh fresh start
    refine ih (names.steps (added.trans (linked link new)) start)
      ⟨fun h is => ?_, fun _ is => Option.some.inj is ▸ new _ rfl, minted.port, minted.hop, minted.buffers⟩
    cases last : listener.last with
    | none => rw [last] at is; exact new h is
    | some _ => rw [last] at is; exact minted.first h is

/-- The socket before the one that is handed over is one of the list too. -/
theorem made_before {ss ss' : Socks} {at_ : sockets.ListenEndpoint} {before here before' : Option sockets.TcpHandle} {left : Usize}
    {refused : Bool} {h : sockets.TcpHandle} (run : MadeRun tcp udp at_ ss before here left refused (.Ok (some (before', h))) ss')
    (start : I ss) (first : ∀ k, here = some k → k.tag ≠ 0#u64) (prior : ∀ k, before = some k → k.tag ≠ 0#u64) :
    ∀ k, before' = some k → k.tag ≠ 0#u64 := by
  generalize is : core.result.Result.Ok (some (before', h)) = answer at run
  induction run with
  | end_ => split at is <;> cases is
  | stale => cases is
  | made => cases is; exact prior
  | waits _ _ _ follows _ ih => exact ih start (fun _ is => names.follows start (is ▸ follows)) first is
  | again _ _ _ listen follows _ ih =>
    have mid := names.step (.listen (first _ rfl) listen) start
    exact ih mid (fun _ is => names.follows mid (is ▸ follows)) first is

theorem unlink_minted {ss ss' : Socks} {listener less : Listening} {before : Option sockets.TcpHandle} {h : sockets.TcpHandle}
    (run : UnlinkRun tcp ss listener before h ss' less) (start : I ss) (prior : ∀ k, before = some k → k.tag ≠ 0#u64)
    (minted : ListenerMinted listener) : ListenerMinted less := by
  obtain ⟨follows, -, -, -⟩ := run
  refine ⟨?_, ?_, minted.port, minted.hop, minted.buffers⟩
  · cases before with
    | none => exact fun _ is => names.follows start (follows.trans (congrArg ok is))
    | some _ => exact minted.first
  · dsimp only
    split
    · exact prior
    · exact minted.last

theorem accept_minted {ss ss' : Socks} {listener kept : Listening} {answer} (run : AcceptRun tcp udp ss listener answer ss' kept)
    (start : I ss) (minted : ListenerMinted listener) : ListenerMinted kept := by
  cases run with
  | refused => exact minted
  | none made fill => exact names.fill_minted fill (names.steps (names.made made start minted.first) start) minted
  | client made unlink fill =>
    have mid := names.steps (names.made made start minted.first) start
    have before := names.made_before made start minted.first nofun
    refine names.fill_minted fill (names.steps (names.unlink unlink mid) mid) (names.unlink_minted unlink mid before minted)

end ListenerNames

/-- The options that `set_listener_options` writes to the listener have no hop limit of zero. -/
theorem SetEachRun.hop {options : sockets.tcp.TcpOptions} {table last : sockets.tcp.TcpSockets TM TE B G C O}
    {here : Option sockets.TcpHandle} {left : Usize} (run : SetEachRun tcp options table here left (.Ok ()) last) :
    options.hop_limit ≠ some 0#u8 := by
  generalize is : core.result.Result.Ok () = answer at run
  induction run with
  | end_ _ hop => exact hop
  | set _ _ _ _ ih => exact ih is
  | _ => cases is

variable {p : PublicProfile} {before after : p.State}

/-- The listener that a call gives the program, new or changed. -/
def PublicCall.givesListener : PublicCall p before after → Option Listening
  | .openListener _ _ _ _ (.Ok listener) _ _ => some listener
  | .accept _ _ _ _ kept _ => some kept
  | .setListenerOptions _ _ _ _ _ kept _ => some kept
  | _ => none

theorem PublicCall.listener_minted (call : PublicCall p before after) (tagged : TcpNamedTagged p.tcp before.sockets.tcp)
    {listener : Listening} (gives : call.givesListener = some listener) : ListenerMinted listener := by
  have names := tcpNamedTagged_names (udp := p.udp) p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory
  cases call with
  | openListener _ _ _ _ answer _ ran =>
    cases answer with
    | Err => cases gives
    | Ok => cases gives; cases listen_run ran with
      | opened _ fits hop port fill =>
        obtain ⟨_, ran, is⟩ := StackAccept.tcp_fits_spec _
        exact names.fill_minted fill tagged ⟨nofun, nofun, port, hop, is.mp (Library.ok_inj (ran.symm.trans fits))⟩
  | accept _ minted _ _ _ ran => cases gives; exact names.accept_minted (accept_run ran) tagged minted
  | setListenerOptions _ minted _ answer _ _ ran =>
    cases gives
    obtain ⟨⟨_, _, _⟩, ran, is⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj is
    obtain ⟨⟨_, _, _⟩, ran, is⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj is
    obtain ⟨⟨_, _, _⟩, ran, is⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj is
    obtain ⟨each, rfl⟩ := set_listener_options_run ran
    refine ⟨minted.first, minted.last, minted.port, ?_, minted.buffers⟩
    cases answer with
    | Ok => exact each.hop
    | Err => exact minted.hop
  | _ => cases gives

theorem ProgramTrace.tagged {iface last : p.Iface} {sockets final : p.Sockets} (calls : ProgramTrace p iface sockets last final)
    (tagged : TcpNamedTagged p.tcp sockets.tcp) : TcpNamedTagged p.tcp final.tcp := by
  induction calls with
  | nil => exact tagged
  | cons _ call _ ih =>
    exact ih ((tcpNamedTagged_frame p.storage.tcpEntries).step (tcpNamedTagged_set p.storage.tcpEntries) p.storage.tcpLayer
      p.storage.tcpMemory (call.socket_step tagged) tagged)

/-- **Every listener a program holds is minted**: from the network the constructors made, after any calls, each call that gives
a listener gives one with `ListenerMinted`. -/
theorem listener_minted {initial : p.State} (start : PublicNetStart p initial) {iface : p.Iface} {sockets : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets iface sockets) {D : Type} {driver : device.Device D} {device : D}
    {after : (p.on driver).State} (call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ after) {listener : Listening}
    (gives : call.givesListener = some listener) : ListenerMinted listener :=
  call.listener_minted (calls.tagged (socketSet_new_tcp_named_tagged p.storage.tcpEntries start.socketsNew)) gives

end StackGlue.Poll
