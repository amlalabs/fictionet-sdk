import IpLayer.Top.ArriveRedirect4
import IpLayer.Top.Held4
import IpLayer.Top.ReasmKept
import IpLayer.Top.SettersKept
import LinkLayer.Top.BareArrive
import StackProofs.Top.Accept.MessagesCount
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollIpNoWaitKept
import StackProofs.Top.Glue.PollNativePublicConfigureRedirect
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsIpFrames

/-! # What the frames that came tell of the state of IP

On bare IP, while no fragment comes: IP counts at most one error for each frame that is no Echo Request, the Redirect in
force came in one of the frames, no IPv4 reassembly is open, and IP waits for nothing (`frames_tell`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerMoves
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The packet `f` is an ICMP Redirect that quotes a packet for `dst`. -/
def RedirectTo (f : List U8) (dst : Nat) : Prop :=
  octet f 9 = 1 ∧ octet f (octet f 0 % 16 * 4) = 5 ∧ long f (octet f 0 % 16 * 4 + 24) = dst

/-- The Redirect in force on IP came in one of the packets `read`, and no IPv4 reassembly is open. -/
structure Brought (read : List (List U8)) (ip : StackEffect.StackIp R MB) : Prop where
  redirect : ∀ r, redirOf ip.host = some r → ∃ f ∈ read, RedirectTo f r.2.1.val
  slots : ∀ i, ¬ SlotOf (ipMem R MB) ip.reasm.slots i .V4

variable {read : List (List U8)}

theorem Brought.step {a b : StackEffect.StackIp R MB} (redirect : redirOf b.host = redirOf a.host ∨ redirOf b.host = none)
    (slots : ∀ i, SlotOf (ipMem R MB) b.reasm.slots i .V4 → SlotOf (ipMem R MB) a.reasm.slots i .V4) :
    IpKept (Brought read) a b := fun held =>
  ⟨fun r is => redirect.elim (fun same => held.redirect r (same ▸ is)) fun none_ => (Option.some_ne_none r (is.symm.trans none_)).elim,
    fun i there => held.slots i (slots i there)⟩

private theorem Brought.still {a b : StackEffect.StackIp R MB} (host : held4 b.host = held4 a.host)
    (reasm : b.reasm = a.reasm) : IpKept (Brought read) a b := .step (.inl (congrArg Prod.snd host)) fun _ => by rw [reasm]; exact id

/-- Only an arrival brings a Redirect or opens a reassembly. -/
theorem brought_quiet (read : List (List U8)) : IpAnswerKeeper (R := R) (MB := MB) (Brought read) where
  notice {_ _ _ below _} up ran := by
    cases below with
    | Packet => exact up.elim
    | _ =>
      exact .step (arrive_redirect4 StackDriven.ipMem_laws ran)
        fun _ here => (arrive_slots4 StackDriven.ipMem_laws ran here).resolve_right id
  unblocked ran := by cases Library.ok_inj ((IpEffect.ip_unblocked_effect (ipMem R MB) _).symm.trans ran); exact .still rfl rfl
  lower_progress ran := by
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) _ with same | same <;> cases Library.ok_inj (same.symm.trans ran) <;>
      exact .still rfl rfl
  set_acquiring4 ran := have ⟨host, reasm, _⟩ := set_acquiring4_kept ran; .still host reasm
  emit ran := .still (emit_held4 ran) (emit_reasm ran)
  unsent {_ _ now why} ran := .still (unsent_held4 (now := now) (why := why) ran) (unsent_reasm (now := now) (why := why) ran)
  want ran := .still (want_held4 ran) (want_reasm ran)
  wrap ran := .still (wrap_held4 ran) (wrap_reasm ran)
  prepare ran := .step (.inl (congrArg Prod.snd (prepare_held4 StackDriven.ipMem_laws ran)))
    fun _ => prepare_slots4 StackDriven.ipMem_laws ran
  expire ran := .step (.inl (congrArg Prod.snd (expire_held4 StackDriven.ipMem_laws ran)))
    fun _ => expire_slots4 StackDriven.ipMem_laws ran
  path_too_big ran := .still (path_too_big_held4 ran) (path_too_big_reasm ran)
  take_failed_v6 ran := by cases Library.ok_inj ((IpEffect.ip_take_failed_v6_effect (ipMem R MB) _).symm.trans ran); exact .still rfl rfl
  path_mtu_clock ran := .still (path_mtu_clock_held4 ran) rfl
  refused ran := .still (refused_held4 ran) (refused_reasm ran)
  release ran := .step (.inl (congrArg Prod.snd (release_held4 ran))) fun _ => release_slots4 StackDriven.ipMem_laws ran

private theorem redirOf_some {host : StackDifftest.StackHost R MB} (r : U32 × U32 × U8 × U32) :
    redirOf host = some r ↔ HasNativeRedirect4 host r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨_, _, _, _⟩ := r
  simp [redirOf, HasNativeRedirect4]

/-- A configuration may end the Redirect in force, and brings none. -/
private theorem brought_configure (read : List (List U8)) : ConfigureKeepsIp R MB (Brought read) := by
  intro before after _ _ _ _ _ applied ran
  cases applied with
  | false => rw [(stack_configure_native_refused ran).1]; exact id
  | true =>
    obtain ⟨⟨stages⟩, -, kept, -⟩ := stack_configure_factor ran
    refine .step ?_ fun _ => by rw [kept.1]; exact id
    cases is : redirOf after.ip.host with
    | none => exact .inr rfl
    | some r =>
      obtain ⟨_, ⟨there, -⟩, -⟩ := (stages.returned_redirect_of_original_iff ..).mp ((redirOf_some r).mp is)
      exact .inl ((redirOf_some r).mpr there).symm

/-- A frame that is no fragment opens no reassembly, and a Redirect that it brings is its own. -/
private theorem frame_brought {s s' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {frame : Slice U8}
    (bare : s.link.medium = .Ip) (whole : word frame.val 6 % 16384 = 0)
    (ran : Stack.deliver_frame (socketUpper tcp udp) s set frame = ok (s', set')) (held : Brought read s.ip) :
    Brought (read ++ [frame.val]) s'.ip := by
  refine deliver_frame_keeps_ip_property (brought_quiet _) _ (fun {packet _ _ _} up arrives => ?_) ran
    ⟨fun r is => (held.redirect r is).imp fun _ => And.imp_left (List.mem_append_left _), held.slots⟩
  have upEq := (Library.ok_pair_inj ((LinkLayerTop.bare_arrive_eq _ bare _ _).symm.trans up)).1
  dsimp only at upEq
  have kind : (∃ cast, packet = .Packet (.Ipv4 frame cast)) ∨ ∃ group, packet = .Packet (.Ipv6 frame group) := by
    split at upEq
    · cases hhead : frame.val.head? with
      | none => rw [hhead] at upEq; cases upEq
      | some first =>
        rw [hhead] at upEq
        dsimp only at upEq
        split at upEq
        · cases upEq; exact .inl ⟨_, rfl⟩
        · split at upEq
          · cases upEq; exact .inr ⟨_, rfl⟩
          · cases upEq
    · cases upEq
  have slots := fun i => arrive_slots4 StackDriven.ipMem_laws arrives (i := i)
  rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have redir := kept_of (arrive_ipv4_redirect4 StackDriven.ipMem_laws arrives (whole_ipWire whole))
    dsimp only [ipHostView, tablesView] at redir
    refine fun there => ⟨fun r is => ?_, fun i here => there.slots i ((slots i here).resolve_right (not_not_intro (whole_ipWire whole)))⟩
    rcases redir with same | brought
    · exact there.redirect r (same ▸ is)
    · obtain ⟨icmp, type, quotes⟩ := brought r is
      simp only [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.v4HeaderLen, FictionetSpec.Ip.v4Ihl,
        byteAt_ipWire, be32_ipWire] at quotes icmp type
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), icmp, type, quotes.symm⟩
  · have redirect := arrive_redirect4 StackDriven.ipMem_laws arrives
    exact .step (.inl (redirect.resolve_right id)) fun i here => (slots i here).resolve_right id

/-- What the packets `read` tell of IP, if none of them is a fragment. -/
def FramesTell (read : List (List U8)) (ip : StackEffect.StackIp R MB) : Prop :=
  (∀ f ∈ read, word f 6 % 16384 = 0) → ErrorsWithin ip.host.limit4 (read.filter notEcho).length ∧ Brought read ip ∧ NoWait ip

/-- A configuration tells nothing else of IP. -/
theorem frames_tell_configure (read : List (List U8)) : ConfigureKeepsIp R MB (FramesTell read) :=
  fun _ _ _ _ _ _ _ _ ran held whole =>
    ⟨by rw [stack_configure_keeps_limit4 ran]; exact (held whole).1, brought_configure read _ _ _ _ _ _ _ _ ran (held whole).2.1,
      configure_no_wait _ _ _ _ _ _ _ _ ran (held whole).2.2⟩

theorem frames_tell : IpAlong (R := R) (MB := MB) tcp udp .Ip FramesTell where
  quiet read := ((quiet_errors _).and ((brought_quiet read).toIpQuietKeeper.and noWaitKeeper.toIpQuietKeeper)).under _
  frame {read} _ _ _ _ frame bare ran held whole := by
    have last := whole _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨errors, brought, waits⟩ := held fun f member => whole f (List.mem_append_left _ member)
    refine ⟨?_, frame_brought bare last ran brought,
      deliver_frame_keeps_ip_property noWaitKeeper.toIpAnswerKeeper _ (fun _ => noWaitKeeper.arrive) ran waits⟩
    rw [List.filter_append, List.length_append]
    rcases frame_counts bare last ran errors with same | ⟨more, other⟩
    · exact ⟨same.1, same.2.trans (by omega)⟩
    · simpa [other] using more

#print axioms frames_tell

end StackAccept
