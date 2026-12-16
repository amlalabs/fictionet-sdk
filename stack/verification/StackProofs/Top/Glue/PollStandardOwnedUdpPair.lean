import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev EntryVec := alloc.vec.Vec sockets.UdpEntry

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem tag_first (id : U32) : ∃ tag, sockets.tag_of id 1#u32 = ok tag := by
  unfold sockets.tag_of
  obtain ⟨high, shift, _, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 id) (y := 32#i32) (by decide) (by decide))
  exact ⟨high ||| (UScalar.cast .U64 1#u32),
    thenOk (by simp [lift]) (thenOk shift (thenOk (by simp [lift]) rfl))⟩

private theorem increment_generation : (0#u32 + 1#u32 : Result U32) = ok 1#u32 := by
  obtain ⟨n, step, value⟩ :=
    Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
  rwa [show n = 1#u32 from UScalar.eq_of_val_eq value] at step

private theorem row_number (n : Usize) (small : n = 0#usize ∨ n = 1#usize) :
    sockets.row_u32 n = ok (some (UScalar.cast .U32 n)) := by
  unfold sockets.row_u32
  simp [lift]
  rcases small with rfl | rfl <;> decide

private def namedEntry (tag : U64) : sockets.UdpEntry :=
  { sockets.UdpEntry.EMPTY with tag, generation := 1#u32, state := .Named }

private def replaceEntry (v : EntryVec) (n : Usize) (entry : sockets.UdpEntry) : EntryVec :=
  alloc.vec.Vec.mk (v.slice.set_opt n (some entry))

private theorem replace_entries (v : EntryVec) (n : Usize) (entry : sockets.UdpEntry) :
    (replaceEntry v n entry).slice.val = v.slice.val.set n.val entry := by
  unfold replaceEntry
  rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]

private theorem entry_mut (entries : EntryVec) (n : Usize) (e : sockets.UdpEntry)
    (entry : entries.slice.val[n.val]? = some e) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      entries.slice n = ok (some e, fun v => entries.slice.set_opt n v) := by
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      entries.slice n = ok (entries.slice.val[n.val]?, fun v => entries.slice.set_opt n v) := by
    unfold core.slice.Slice.get_mut
    rfl
  rwa [entry] at read

private theorem as_mut_entries (entries : EntryVec) :
    udpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut entries =
      ok (entries.slice, alloc.vec.Vec.mk) := rfl

private theorem add_at_free (entries : EntryVec) (id : U32) (count next n : Usize) (tag : U64)
    (small : n = 0#usize ∨ n = 1#usize)
    (entry : entries.slice.val[n.val]? = some sockets.UdpEntry.EMPTY)
    (tagCall : sockets.tag_of id 1#u32 = ok tag)
    (incr : count + 1#usize = ok next) :
    sockets.udp.UdpSockets.add_loop udpMemory entries count id 2#usize n =
      ok (.Ok ⟨tag, UScalar.cast .U32 n⟩, replaceEntry entries n (namedEntry tag), next) := by
  have inside : n < 2#usize := by rcases small with rfl | rfl <;> decide
  have free : sockets.UdpEntry.EMPTY.state = .Free := by rw [sockets.UdpEntry.EMPTY]
  have generation : sockets.UdpEntry.EMPTY.generation = 0#u32 := by rw [sockets.UdpEntry.EMPTY]
  have fits : (0#u32 : U32) < core.num.U32.MAX := by decide
  rw [sockets.udp.UdpSockets.add_loop]
  simp only [inside, ↓reduceIte]
  apply thenOk (as_mut_entries entries)
  apply thenOk (entry_mut entries n sockets.UdpEntry.EMPTY entry)
  change (((match sockets.UdpEntry.EMPTY.state with
    | .Free => ok true
    | .Named => ok false
    | .Leaving => ok false) : Result Bool) >>= (fun b => if b then _ else _)) = _
  rw [free]
  apply thenOk (rfl : ok true = ok true)
  simp only [↓reduceIte, generation, fits, increment_generation, Std.bind_ok, tagCall, incr,
    row_number n small, namedEntry, replaceEntry]

private theorem add_after_named (entries : EntryVec) (id : U32) (e : sockets.UdpEntry)
    (entry : entries.slice.val[0]? = some e) (named : e.state = .Named)
    (keep : replaceEntry entries 0#usize e = entries) :
    sockets.udp.UdpSockets.add_loop udpMemory entries 1#usize id 2#usize 0#usize =
      sockets.udp.UdpSockets.add_loop udpMemory entries 1#usize id 2#usize 1#usize := by
  have inside : (0#usize : Usize) < 2#usize := by decide
  rw [sockets.udp.UdpSockets.add_loop]
  simp only [inside, ↓reduceIte]
  apply thenOk (as_mut_entries entries)
  apply thenOk (entry_mut entries 0#usize e entry)
  change (((match e.state with
    | .Free => ok true
    | .Named => ok false
    | .Leaving => ok false) : Result Bool) >>= (fun b => if b then _ else _)) = _
  rw [named]
  apply thenOk (rfl : ok false = ok false)
  simp only [Bool.false_eq_true, ↓reduceIte, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
    Std.bind_ok]
  exact congrArg (fun entries' =>
    sockets.udp.UdpSockets.add_loop udpMemory entries' 1#usize id 2#usize 1#usize) keep

private theorem add_udp_of_loop (ss : AppVecSockets) (h : sockets.UdpHandle)
    (entries : EntryVec) (next : Usize)
    (rows : sockets.udp.UdpSockets.rows udpMemory ss.udp = ok 2#usize)
    (run : sockets.udp.UdpSockets.add_loop udpMemory ss.udp.entries ss.udp.count ss.udp.set 2#usize 0#usize =
      ok (.Ok h, entries, next)) :
    sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory ss =
      ok (.Ok h, { ss with udp := { ss.udp with entries, count := next } }) := by
  unfold sockets.SocketSet.add_udp sockets.udp.UdpSockets.add
  exact thenOk (thenOk rows (thenOk run rfl)) rfl

/-- Two successful public calls with distinct UDP handles and the actual
entry readback identifying each returned socket. -/
structure StandardOwnedUdpPair
    (ss s₁ s₂ : AppVecSockets) (a b : sockets.UdpHandle) : Prop where
  first : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss =
    ok (.Ok a, s₁)
  second : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ =
    ok (.Ok b, s₂)
  firstRow : a.row = 0#u32
  secondRow : b.row = 1#u32
  distinct : a ≠ b
  count : s₂.udp.count = 2#usize
  native : s₂.udp.udp = ss.udp.udp
  payload4Max : s₂.udp.payload4_max = ss.udp.payload4_max
  entries : s₂.udp.entries.slice.val =
    [{ sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := .Named },
     { sockets.UdpEntry.EMPTY with tag := b.tag, generation := 1#u32, state := .Named }]
  idle : OwnedSocketIdle s₂

/-- Two actual `add_udp` calls from the standard owned setup return handles
for its two named entries. -/
theorem standard_owned_add_udp_pair {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss : AppVecSockets}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss) :
    ∃ (a b : sockets.UdpHandle) (s₁ s₂ : AppVecSockets), StandardOwnedUdpPair ss s₁ s₂ a b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, count, _, rows, _, initial, _, _, _, _, idle⟩ := start
  obtain ⟨tag, tagCall⟩ := tag_first ss.udp.set
  let entry := namedEntry tag
  let first := replaceEntry ss.udp.entries 0#usize entry
  let second := replaceEntry first 1#usize entry
  let s₁ : AppVecSockets := { ss with udp := { ss.udp with entries := first, count := 1#usize } }
  let s₂ : AppVecSockets := { s₁ with udp := { s₁.udp with entries := second, count := 2#usize } }
  have hFirst : first.slice.val = [entry, sockets.UdpEntry.EMPTY] := by
    rw [show first = replaceEntry ss.udp.entries 0#usize entry from rfl, replace_entries, initial]
    rfl
  have hSecond : second.slice.val = [entry, entry] := by
    rw [show second = replaceEntry first 1#usize entry from rfl, replace_entries, hFirst]
    rfl
  have hZero : ss.udp.entries.slice.val[(0#usize : Usize).val]? =
      some sockets.UdpEntry.EMPTY := by rw [initial]; rfl
  have hNamed : first.slice.val[(0#usize : Usize).val]? = some entry := by rw [hFirst]; rfl
  have hOne : first.slice.val[(1#usize : Usize).val]? = some sockets.UdpEntry.EMPTY := by
    rw [hFirst]
    rfl
  have keep : replaceEntry first 0#usize entry = first := by
    have valEq : (replaceEntry first 0#usize entry).slice.val = first.slice.val := by
      rw [replace_entries, hFirst]
      rfl
    exact congrArg alloc.vec.Vec.mk (Slice.ext _ _ valEq)
  have firstRun : sockets.udp.UdpSockets.add_loop udpMemory ss.udp.entries
      ss.udp.count ss.udp.set 2#usize 0#usize = ok (.Ok ⟨tag, 0#u32⟩, first, 1#usize) := by
    rw [count]
    have cast : (UScalar.cast .U32 0#usize : U32) = 0#u32 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      decide
    simpa only [cast] using add_at_free _ _ _ _ _ _ (Or.inl rfl) hZero tagCall
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  have secondRun : sockets.udp.UdpSockets.add_loop udpMemory first
      1#usize ss.udp.set 2#usize 0#usize = ok (.Ok ⟨tag, 1#u32⟩, second, 2#usize) := by
    rw [add_after_named _ _ _ hNamed rfl keep]
    have cast : (UScalar.cast .U32 1#usize : U32) = 1#u32 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      decide
    simpa only [cast] using add_at_free _ _ _ _ _ _ (Or.inr rfl) hOne tagCall
      (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  exact ⟨⟨tag, 0#u32⟩, ⟨tag, 1#u32⟩, s₁, s₂, ⟨add_udp_of_loop ss _ _ _ rows firstRun,
    add_udp_of_loop s₁ _ _ _ rows secondRun, rfl, rfl,
    fun equal => (by decide : (0#u32 : U32) ≠ 1#u32) (congrArg sockets.UdpHandle.row equal), rfl, rfl, rfl,
    hSecond, ⟨idle.tcpDeferred, idle.tcpReports, idle.udpDeferred, idle.udpError, idle.generation, idle.tcpIdle, idle.tcpFacade⟩⟩⟩

/-- The standard owned interface and socket constructors, followed by two
successful public UDP additions from the returned socket set. -/
theorem standard_owned_interface_and_udp_pair
    {D : Type} (driver : device.Device D) (dev : D)
    (address : Option (Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (now : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    {caps : device.DeviceCapabilities} {medium : fictionet_layer_link.Medium} {mac : Array U8 6#usize}
    (capabilities : driver.capabilities dev = ok caps)
    (linkConfig : iface.link_of caps address = ok (medium, mac, 1500#usize))
    (valid : LinkEffect.isInvalidEthAddress medium mac = false) :
    ∃ (s : iface.InterfaceOf 7172#usize 6000#usize) (ss s₁ s₂ : AppVecSockets) (a b : sockets.UdpHandle),
      iface.InterfaceOf.new 7172#usize 6000#usize driver address sources ports dev now =
        ok (some s, dev) ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      StandardOwnedUdpPair ss s₁ s₂ a b := by
  obtain ⟨s, ss, makesInterface, mtu, start⟩ := standard_owned_interface_and_sockets
    driver dev address sources ports now id tcpKey udpKey capabilities linkConfig valid
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  exact ⟨s, ss, s₁, s₂, a, b, makesInterface, mtu, start, pair⟩

private theorem owned_udp_lookup (ss : AppVecSockets) (n : Usize) (h : sockets.UdpHandle)
    (small : n = 0#usize ∨ n = 1#usize)
    (row : (UScalar.cast .U32 n : U32) = h.row)
    (read : ss.udp.entries.slice.val[n.val]? = some (namedEntry h.tag)) :
    sockets.SocketSet.udp_at vecTcpSocketsMemory udpMemory ss n = ok (some h) ∧
    sockets.udp.UdpSockets.row_of udpMemory ss.udp h = ok (.Ok n) := by
  have entries : udpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries =
      ok ss.udp.entries.slice := rfl
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      ss.udp.entries.slice n = ok (some (namedEntry h.tag)) := by
    change ok ss.udp.entries.slice.val[n.val]? = _
    rw [read]
  have reverse : (UScalar.cast .Usize h.row : Usize) = n := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq, ← row, UScalar.cast_val_eq]
    rcases small with rfl | rfl <;> decide
  have named : (namedEntry h.tag).state = .Named := rfl
  have tag : (namedEntry h.tag).tag = h.tag := rfl
  constructor
  · unfold sockets.SocketSet.udp_at sockets.udp.UdpSockets.handle_at
    apply thenOk entries
    apply thenOk get
    apply thenOk (row_number n small)
    simp only [named, tag, row]
  · unfold sockets.udp.UdpSockets.row_of
    have cast : (lift (UScalar.cast .Usize h.row) : Result Usize) = ok n := by rw [reverse]; simp [lift]
    apply thenOk cast
    apply thenOk entries
    apply thenOk get
    simp only [tag, ↓reduceIte]

/-- The public indexed lookup recovers each returned handle, and the
lookup used by UDP socket calls resolves each handle to its own row. -/
theorem standard_owned_udp_pair_lookup {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) :
    sockets.SocketSet.udp_at vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₂ 0#usize = ok (some a) ∧
    sockets.SocketSet.udp_at vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₂ 1#usize = ok (some b) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂.udp a = ok (.Ok 0#usize) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂.udp b = ok (.Ok 1#usize) := by
  have firstCast : (UScalar.cast .U32 0#usize : U32) = a.row := by
    rw [pair.firstRow]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  have secondCast : (UScalar.cast .U32 1#usize : U32) = b.row := by
    rw [pair.secondRow]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  obtain ⟨first, firstRow⟩ := owned_udp_lookup s₂ 0#usize a (Or.inl rfl) firstCast (by
    rw [pair.entries]
    rfl)
  obtain ⟨second, secondRow⟩ := owned_udp_lookup s₂ 1#usize b (Or.inr rfl) secondCast (by
    rw [pair.entries]
    rfl)
  exact ⟨first, second, firstRow, secondRow⟩

#print axioms StandardOwnedUdpPair
#print axioms standard_owned_add_udp_pair
#print axioms standard_owned_interface_and_udp_pair
#print axioms standard_owned_udp_pair_lookup

end StackGlue.Poll
