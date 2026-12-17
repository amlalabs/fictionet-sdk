import StackProofs.Top.Glue.PollAnyIpSender4Built
import StackProofs.Top.Glue.PollNativeIpAdmissionStack

/-! What the stack's host answers to an IPv4 send from any source, on its invariant and with
`any_ip` on or off: the next hop from an address held or only taken in, and the header, which
takes the same way for both. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Std.Array U8 4#usize}

/-- The next hop of a send with the longest live static route for its destination. -/
def SenderHop4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (redir : Option (U32 × U32 × U8 × U32)) (now : U64) (src dst : U32) (tos : U8) (hop : Option U32) : Prop :=
  ∃ staticGateway : Option U32,
    LongestPrefixRoute4 (staticRoutes4Of r4) dst.bv now.val (staticGateway.map UScalar.bv) ∧
    hop = senderHop4 c e4 r4 redir now staticGateway src dst tos

/-- A source the host does not only take in: the next hop is the configured one. -/
theorem senderHop4_configured {redir : Option (U32 × U32 × U8 × U32)} {now : U64} {src dst : U32} {tos : U8}
    {hop : Option U32} (no : takenSender4 c e4 r4 now src = false) :
    SenderHop4 c e4 r4 redir now src dst tos hop ↔ ConfiguredHop4 c e4 r4 redir now src dst tos hop := by
  unfold SenderHop4 ConfiguredHop4
  simp only [senderHop4_of_no no]

/-- Without static routes the next hop is the configured one. -/
theorem senderHop4_empty {redir : Option (U32 × U32 × U8 × U32)} {now : U64} {src dst : U32} {tos : U8}
    {hop : Option U32} : SenderHop4 c e4 [] redir now src dst tos hop ↔ hop = hop4For c e4 redir src dst tos :=
  (senderHop4_configured takenSender4_nil).trans configuredHop4_empty

/-- From an address held the next hop has no special case. -/
theorem own_source4_of_any {host : StackDifftest.StackHost R MB}
    (addr4 : ∃ addresses,
      (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses ∧
      host.v4_len.val ≤ addresses.length ∧ addresses.val.take host.v4_len.val = e4)
    {src : U32} (held : e4.any (fun e => e.address == src) = true) : OwnSource4 (ipMem R MB) host src := by
  obtain ⟨cidr, inside, same⟩ := List.any_eq_true.mp held
  exact own_source4_of_held addr4 ⟨cidr, inside, congrArg UScalar.val (beq_iff_eq.mp same)⟩

theorem senderHop4_none {redir : Option (U32 × U32 × U8 × U32)} {now : U64} {selected : Option U32} {src dst : U32}
    {tos : U8} (none_ : none = senderHop4 c e4 r4 redir now selected src dst tos) :
    none = hop4WithStatic c e4 redir selected src dst tos := by
  unfold senderHop4 at none_
  split at none_
  · cases none_
  · exact none_

/-- The stack's reading under the native invariant. -/
theorem IpNativeEvolvedInv.sender_reads {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    IpAdmissionReads (ipMem R MB) s.host (ipAdmissionView s.host) ∧
    (ipAdmissionView s.host).config = { c with reassembly_timeout_ms := times.stored } ∧
    (ipAdmissionView s.host).addresses4 = e4 ∧
    (ipAdmissionView s.host).routes4 = r4 := by
  obtain ⟨addrs, read, fits, taken⟩ := inv.addr4
  obtain rfl : addrs = s.host.v4.to_slice := (Library.ok_inj read).symm
  obtain ⟨addrs6, read6, fits6, _⟩ := inv.addr6
  obtain rfl : addrs6 = s.host.v6.to_slice := (Library.ok_inj read6).symm
  exact ⟨ipAdmissionView_reads s.host (by simpa using fits) (by simpa using fits6), inv.stored,
    by simpa [ipAdmissionView] using taken, inv.routes4Take⟩

/-- What the host only takes in and sends from, read off its own answers. -/
theorem IpNativeEvolvedInv.takenSender4_run {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (src : U32) :
    ∃ takes holds, v4.Host.any_ip_ours4 (ipMem R MB) s.host src = ok takes ∧
      Host.holds4 (ipMem R MB) s.host src = ok holds ∧
      v4.broadcast_hop4 (ipMem R MB) s.host src = ok (bcastHop4 e4 src) ∧
      holds = e4.any (fun cidr => decide (cidr.address = src)) ∧
      takenSender4 c e4 r4 s.host.now src = (takes && !holds && !bcastHop4 e4 src) := by
  obtain ⟨reads, config, held, rows⟩ := inv.sender_reads
  obtain ⟨addresses, readAddresses, fits, same⟩ := reads.addresses4
  obtain ⟨wide, wideRun, wideIs⟩ :=
    ok_of_spec (broadcast_hop4_spec (ipMem R MB) s.host addresses readAddresses fits src)
  refine ⟨_, _, reads.takes4_run src, reads.holds4_run src, ?_, ?_, ?_⟩
  · rw [wideRun, wideIs, ← same, held]
  · rw [IpAdmissionView.holds4, held]
  · have holds : (ipAdmissionView s.host).holds4 =
        fun router => e4.any fun cidr => decide (cidr.address = router) := by
      funext router; rw [IpAdmissionView.holds4, held]
    unfold takenSender4 IpAdmissionView.takes4
    rw [config, rows, holds]
    rfl

/-- The native next hop from a source the host sends from, with the row its table scan selects. -/
theorem IpNativeEvolvedInv.sender_lookup4 {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8)
    (own : takenSender4 c e4 r4 s.host.now src = true ∨ OwnSource4 (ipMem R MB) s.host src) :
    routes.lookup4 s.host.routes4.to_slice s.host.routes4_len dst s.host.now =
        ok (selectRoute4 r4 dst s.host.now) ∧
      SenderHop4 c e4 r4 (redirOf s.host) s.host.now src dst tos
        (senderHop4 c e4 r4 (redirOf s.host) s.host.now (selectRoute4 r4 dst s.host.now) src dst tos) ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos s.host.now =
        ok (senderHop4 c e4 r4 (redirOf s.host) s.host.now (selectRoute4 r4 dst s.host.now) src dst tos) := by
  obtain ⟨takes, holds, takesRun, holdsRun, _, holdsIs, is⟩ := inv.takenSender4_run src
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨selected, tableRun, longest, hopSpec⟩ := next_hop4_for_at_static_taken_spec
    (ipMem R MB) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos s.host.now takesRun
  have rows : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    simpa only [Array.val_to_slice, liveRoutes4] using inv.routes4Take
  have chosen : selected = selectRoute4 r4 dst s.host.now := by
    have scan := lookup4_eq_selectRoute4 s.host.routes4.to_slice s.host.routes4_len dst s.host.now
    rw [rows] at scan
    exact Library.ok_inj (tableRun.symm.trans scan)
  subst chosen
  rw [rows] at longest
  obtain ⟨hop, hopRun, hopIs⟩ := ok_of_spec hopSpec
  rw [inv.stored, entries] at hopIs
  change hop = if takes && takenDirect4 e4 src dst then some dst else
    hop4WithStatic c e4 (redirOf s.host) (selectRoute4 r4 dst s.host.now) src dst tos at hopIs
  have same : hop = senderHop4 c e4 r4 (redirOf s.host) s.host.now (selectRoute4 r4 dst s.host.now) src dst tos := by
    rw [hopIs]
    unfold senderHop4
    rcases own with yes | ⟨_, ours, held⟩
    · rw [yes]
      rw [yes] at is
      cases takes with
      | true => rfl
      | false => cases is
    · cases Library.ok_inj (ours.symm.trans takesRun)
      cases takes with
      | false => rw [is]; rfl
      | true =>
        cases Library.ok_inj ((held rfl).symm.trans holdsRun)
        have far : takenDirect4 e4 src dst = false := by
          unfold takenDirect4; rw [← holdsIs]; rfl
        rw [far]; simp
  exact ⟨tableRun, ⟨_, longest, rfl⟩, by rw [hopRun, same]⟩

/-- With an IPv4 static route nothing is cached, so the header from an address only taken in
takes the way of a held one. -/
theorem IpNativeEvolvedInv.header_taken4 {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {top : U32}
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ttl : IpEffect.ttl4 s.host rq ≠ 0#u8)
    (shift : core.num.U32.from_be_bytes sa >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
    (is : takenSender4 c e4 r4 s.host.now (core.num.U32.from_be_bytes sa) = true)
    {r : layer.Sending (Frame U32) SendRefusal}
    (route : IpEffect.Route4 (ipMem R MB) s.host rq top (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) r) :
    Host.header_for (ipMem R MB) s.host rq = ok r := by
  obtain ⟨takes, holds, takesRun, holdsRun, wideRun, holdsIs, same⟩ :=
    inv.takenSender4_run (core.num.U32.from_be_bytes sa)
  rw [is] at same
  have parts : takes = true ∧ holds = false ∧ bcastHop4 e4 (core.num.U32.from_be_bytes sa) = false := by
    generalize bcastHop4 e4 (core.num.U32.from_be_bytes sa) = wide at same ⊢
    revert same
    cases takes <;> cases holds <;> cases wide <;> decide
  obtain ⟨rfl, rfl, narrow⟩ := parts
  rw [narrow] at wideRun
  have rows : r4 ≠ [] := by rintro rfl; rw [takenSender4_nil] at is; cases is
  have noCache : IpEffect.cachedHop4 s.host.last4 (core.num.U32.from_be_bytes da) = none := by
    have empty := inv.routeCache.last4_empty rows
    rcases h : s.host.last4 with ⟨_, hop⟩
    rw [h] at empty
    simp [IpEffect.cachedHop4, show hop = none from empty]
  refine (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
    (.anyIp destination source ttl shift assigned holdsRun takesRun
      ((IpEffect.header_any_ip4_effect (ipMem R MB) _ _ _ _ _).mpr ?_))
  cases route with
  | badDestination first bad => exact .refused first bad
  | routed first notZero notLoopback found made header =>
    cases found with
    | lookup _ hop => exact .routed first notZero notLoopback hop made header wideRun
    | cached _ cache => rw [noCache] at cache; cases cache

/-- An answer for an address taken in, other than a refusal of the arguments, took that way, and
the host sends from that address. -/
theorem IpNativeEvolvedInv.taken_of_anyIp {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {top src dst : U32}
    (holdsRun : Host.holds4 (ipMem R MB) s.host src = ok false)
    (oursRun : v4.Host.any_ip_ours4 (ipMem R MB) s.host src = ok true)
    {r : layer.Sending (Frame U32) SendRefusal}
    (header : Host.header_any_ip4 (ipMem R MB) s.host rq src dst = ok r)
    (legal : r ≠ .Never .Arguments) :
    takenSender4 c e4 r4 s.host.now src = true ∧ IpEffect.Route4 (ipMem R MB) s.host rq top src dst r := by
  obtain ⟨takes, holds, takesRun, holdsRun', wideRun, _, same⟩ := inv.takenSender4_run src
  cases Library.ok_inj (takesRun.symm.trans oursRun)
  cases Library.ok_inj (holdsRun'.symm.trans holdsRun)
  cases (IpEffect.header_any_ip4_effect (ipMem R MB) _ _ _ _ _).mp header with
  | refused | broadcast => exact absurd rfl legal
  | routed first notZero notLoopback hop made answer narrow =>
    rw [Library.ok_inj (wideRun.symm.trans narrow)] at same
    have is : takenSender4 c e4 r4 s.host.now src = true := same
    have rows : r4 ≠ [] := by rintro rfl; rw [takenSender4_nil] at is; cases is
    have noCache : IpEffect.cachedHop4 s.host.last4 dst = none := by
      have empty := inv.routeCache.last4_empty rows
      rcases h : s.host.last4 with ⟨_, hop⟩
      rw [h] at empty
      simp [IpEffect.cachedHop4, show hop = none from empty]
    exact ⟨is, .routed first notZero notLoopback (.lookup (.inr noCache) hop) made answer⟩

/-- From an address the host neither holds nor sends from, the arguments are refused. -/
theorem IpNativeEvolvedInv.header_unsent4 {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {top : U32}
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ttl : IpEffect.ttl4 s.host rq ≠ 0#u8)
    (shift : core.num.U32.from_be_bytes sa >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
    (holdsRun : Host.holds4 (ipMem R MB) s.host (core.num.U32.from_be_bytes sa) = ok false)
    (no : takenSender4 c e4 r4 s.host.now (core.num.U32.from_be_bytes sa) = false) :
    Host.header_for (ipMem R MB) s.host rq = ok (.Never .Arguments) := by
  obtain ⟨takes, holds, takesRun, holdsRun', wideRun, _, same⟩ :=
    inv.takenSender4_run (core.num.U32.from_be_bytes sa)
  cases Library.ok_inj (holdsRun'.symm.trans holdsRun)
  refine (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr ?_
  cases takes with
  | false => exact .unowned destination source ttl shift assigned holdsRun takesRun
  | true =>
    have wide : bcastHop4 e4 (core.num.U32.from_be_bytes sa) = true := by simpa [no] using same
    rw [wide] at wideRun
    refine .anyIp destination source ttl shift assigned holdsRun takesRun
      ((IpEffect.header_any_ip4_effect (ipMem R MB) _ _ _ _ _).mpr ?_)
    obtain ⟨first, firstRun, _⟩ := ok_of_spec
      (U32.ShiftRight_IScalar_spec (core.num.U32.from_be_bytes da) 24#i32 (by decide) (by decide))
    by_cases bad : first = 0#u32 ∨ first = 127#u32
    · exact .refused firstRun bad
    · exact .broadcast firstRun (fun h => bad (.inl h)) (fun h => bad (.inr h)) wideRun

#print axioms IpNativeEvolvedInv.sender_lookup4
#print axioms IpNativeEvolvedInv.header_taken4
#print axioms IpNativeEvolvedInv.taken_of_anyIp
#print axioms IpNativeEvolvedInv.header_unsent4

end StackGlue.Poll
