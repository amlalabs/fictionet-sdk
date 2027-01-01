import DnsEngine.Effect.Lib.Search
import DnsEngine.Record.Resolver.Memory
import Millis

/-! # What `begin` writes: the row of a new lookup, and those of its servers -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

/-- The row a lookup starts with for the server `x`, asked from `own` when an address of
this host fits it. -/
def startOf (x : Server) (own : Option fictionet_core.addresses.Address) : lookup.ServerRow :=
  { lookup.ServerRow.EMPTY with
    remote := x.remote, «local» := own.getD NO_ENDPOINT.address, removed := own.isNone }

/-- `begin` writes the rows of the servers from place `i` on. -/
theorem begin_loop_ok (lawful : MemoryLawful mem) {table table' : S} {held : D}
    {addresses : Slice fictionet_core.addresses.Address} {rows : Slice lookup.ServerRow}
    (own : mem.coreconvertAsRefSelf_AddressesSliceAddressInst.as_ref held = ok addresses)
    (is_ : mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref table = ok rows)
    (first : Usize) (servers : Slice Server) (i : Usize)
    (run : resolver.Resolver.begin_loop mem table held first servers i = ok table') :
    ∃ rows', mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref table' = ok rows' ∧
      (∀ j, j < first.val + i.val ∨ first.val + servers.val.length ≤ j →
        rows'.val[j]? = rows.val[j]?) ∧
      ∀ k x, i.val ≤ k → servers.val[k]? = some x → ∃ here,
        resolver.local_for addresses x = ok here ∧
        rows'.val[first.val + k]? = some (startOf x here) := by
  rw [resolver.Resolver.begin_loop.eq_def] at run
  by_cases below : i.val < servers.val.length
  · obtain ⟨next, step, after⟩ := Loop.loopIndex_next i (Slice.len servers) (by simpa using below)
    simp only [show i < Slice.len servers by simpa using below, ↓reduceIte, bind_ok,
      index_eq servers i below, own, step] at run
    obtain ⟨here, fits, run⟩ := bind_ok_inv run
    obtain ⟨address, name_, run⟩ := bind_ok_inv run
    obtain ⟨⟨view, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨place, sum, run⟩ := bind_ok_inv run
    obtain ⟨new, puts, run⟩ := bind_ok_inv run
    have at_ := add_val sum
    obtain ⟨inside, is₁, set⟩ := written lawful.servers is_ takes puts
    obtain ⟨rows', is', same, news⟩ := begin_loop_ok lawful own is₁ first servers next run
    refine ⟨rows', is', fun j out => ?_, fun k x low at_k => ?_⟩
    · rw [same j (by omega), set, List.getElem?_set_ne (by omega)]
    · rcases Nat.eq_or_lt_of_le low with rfl | low
      · obtain rfl := Option.some.inj ((List.getElem?_eq_getElem below).symm.trans at_k)
        refine ⟨here, fits, ?_⟩
        rw [same _ (by omega), set, ← at_, List.getElem?_set_self inside]
        cases here <;> cases ok_inj name_ <;> rfl
      · exact news k x (by omega) at_k
  · simp only [show ¬ i < Slice.len servers by simpa using below, ↓reduceIte] at run
    obtain rfl := ok_inj run
    refine ⟨rows, is_, fun _ _ => rfl, fun k x low at_k => ?_⟩
    have := (List.getElem?_eq_some_iff.mp at_k).1
    omega
termination_by servers.val.length - i.val
decreasing_by omega

/-- `lookup_most_ms`: the work, each unit with the longest wait. -/
theorem longest_ok (set : resolver.Settings) {ms : U64}
    (run : resolver.Settings.lookup_most_ms set = ok ms) :
    ms.val = min core.num.U64.MAX.val (max 300000 set.tcp_wait_ms.val * set.work.val) := by
  simp only [resolver.Settings.lookup_most_ms, resolver.RETRY_MOST_MS] at run
  obtain ⟨wait, longer, run⟩ := bind_ok_inv run
  have wait_ : wait.val = max 300000 set.tcp_wait_ms.val := by
    split at longer <;> rename_i less <;> obtain rfl := ok_inj longer <;>
      simp [UScalar.lt_equiv] at less ⊢ <;> omega
  have product := U64.checked_mul_bv_spec wait (UScalar.cast .U64 set.work)
  have cast : (UScalar.cast .U64 set.work : U64).val = set.work.val := by
    simp
  simp only [lift, bind_ok] at run
  have top : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  rw [cast, wait_] at product
  generalize max 300000 set.tcp_wait_ms.val * set.work.val = most at product ⊢
  split at product <;> rename_i case_
  all_goals simp only [case_] at run; obtain rfl := ok_inj run; omega

variable {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- The deadline a lookup starts with, from the program's and the longest time. -/
private theorem sooner_ok {asked opened now most deadline : U64} {bound : Nat}
    (longest : most.val = min core.num.U64.MAX.val bound)
    (run : (if core.num.U64.saturating_sub asked opened < core.num.U64.saturating_add now most
        then ok (core.num.U64.saturating_sub asked opened)
        else ok (core.num.U64.saturating_add now most)) = ok deadline) :
    deadline.val = min (asked.val - opened.val) (now.val + bound) := by
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have own := Library.u64_saturating_sub_val asked opened
  have last := Library.u64_saturating_add_val now most
  generalize core.num.U64.saturating_sub asked opened = own_ at own run
  generalize core.num.U64.saturating_add now most = last_ at last run
  split at run <;> obtain rfl := ok_inj run <;> scalar_tac

/-- `begin` writes the row of the lookup and those of its servers, and nothing else. -/
theorem begin_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t) {slot : Usize}
    {asked : fictionet_engine_dns.Lookup}
    (run : resolver.Resolver.begin mem r slot asked = ok r') :
    slot.val < t.lookups.val.length ∧ ∃ (t' : Tables) (row : lookup.LookupRow), TablesOf mem r' t' ∧
      r' = { r with lookups := r'.lookups, servers := r'.servers } ∧
      t' = { t with lookups := t'.lookups, servers := t'.servers } ∧
      t'.lookups.val = t.lookups.val.set slot.val row ∧
      (∃ deadline : U64, deadline.val = min (asked.deadline.micros.val ⌈/⌉ 1000 - r.opened.val)
          (r.now.val + r.settings.work.val * max 300000 r.settings.tcp_wait_ms.val) ∧
        row = {
          state := .Live, handle := asked.handle, question := asked.question, deadline := deadline
          mode := asked.edns, tcp_first := asked.tcp_first, servers := Slice.len asked.servers
          attempts := 0#usize, next := r.now, remaining := r.settings.work, tcp := asked.tcp_first
          edns := match asked.edns with | .Off => false | _ => true
          udp_bytes := r.settings.udp_reply_bytes
          middle_size_tried := false, preferred := none }) ∧
      (∀ j, j < slot.val * r.settings.servers.val ∨
          slot.val * r.settings.servers.val + asked.servers.val.length ≤ j →
        t'.servers.val[j]? = t.servers.val[j]?) ∧
      ∀ k x, asked.servers.val[k]? = some x → ∃ here,
        resolver.local_for t.addresses x = ok here ∧
        t'.servers.val[slot.val * r.settings.servers.val + k]? = some (startOf x here) := by
  simp only [resolver.Resolver.begin, Machines.as_micros_eq, lift, bind_ok] at run
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨own, rounds, value⟩ := Library.ok_of_spec
    (core.num.U64.div_ceil.spec asked.deadline.micros 1000#u64 (by simp))
  rw [rounds, bind_ok] at run
  obtain ⟨most, longest, run⟩ := bind_ok_inv run
  obtain ⟨servers, loop, run⟩ := bind_ok_inv run
  obtain ⟨deadline, sooner, run⟩ := bind_ok_inv run
  obtain ⟨off, mode, run⟩ := bind_ok_inv run
  obtain ⟨⟨view, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨new, puts, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨rows, is_, same, news⟩ := begin_loop_ok lawful tables.addresses tables.servers _ _ _ loop
  obtain ⟨inside, are, set⟩ := written lawful.lookups tables.lookups takes puts
  refine ⟨inside, { t with lookups := new, servers := rows }, _,
    { tables with lookups := are, servers := is_ }, rfl, rfl, set, ⟨deadline, ?_, ?_⟩, ?_, ?_⟩
  · rw [← show own.val = asked.deadline.micros.val ⌈/⌉ 1000 from value]
    exact sooner_ok (mul_comm r.settings.work.val _ ▸ longest_ok _ longest) sooner
  · cases edns : asked.edns <;> rw [edns] at mode <;> obtain rfl := ok_inj mode <;> simp
  · simpa [mul_val product] using same
  · simpa [mul_val product] using news

/-- The rows that `begin` writes name the servers that were asked for, in their order. -/
theorem begin_remotes {t' : Tables} {set : resolver.Settings} {slot : Usize}
    {asked : Slice Server} {row : lookup.LookupRow} (many : row.servers = Slice.len asked)
    (news : ∀ k x, asked.val[k]? = some x → ∃ here,
      resolver.local_for t.addresses x = ok here ∧
      t'.servers.val[slot.val * set.servers.val + k]? = some (startOf x here)) :
    (t'.serversOf set slot row).map (·.remote) = asked.val.map (·.remote) := by
  refine List.ext_getElem? fun k => ?_
  simp only [Tables.serversOf, many, List.getElem?_map, List.getElem?_take, List.getElem?_drop,
    Slice.len_val]
  split
  · rename_i below
    have at_k := List.getElem?_eq_getElem below
    obtain ⟨here, -, is_⟩ := news k _ at_k
    simp [is_, at_k, startOf]
  · rename_i past
    simp [List.getElem?_eq_none (Nat.not_lt.1 past)]

end DnsResolver
