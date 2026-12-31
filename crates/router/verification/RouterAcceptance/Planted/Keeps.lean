import RouterAcceptance.Planted.Replay

/-! # What a contained router can hold

`Known came k`: `k` is one of the packets that came in, or a message about one that quotes only it. Every move of a
router whose rule changes nothing keeps it so (`Sound.move`), and what goes out is such a packet by the hop that the
routes in force give it (`Leaves`). The packets are UDP without options, so that no echo reply and no source route is in
question, and all ports are bare IP. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable {R : Type}

/-- What every move keeps, and what is true of all it sends, is so of any number of moves. -/
theorem moves_keep {rule : Rule R} {holds : View R → Prop} {fine : Sent → Prop}
    (one : ∀ {v out after}, holds v → Move rule v out after → holds after ∧ ∀ s ∈ out, fine s) {v after : View R}
    {out : List Sent} (moves : Moves rule v out after) (start : holds v) : holds after ∧ ∀ s ∈ out, fine s := by
  induction moves with
  | none => exact ⟨start, by simp⟩
  | next move _ more =>
    have ⟨mid, first⟩ := one start move
    have ⟨last, others⟩ := more mid
    exact ⟨last, fun s mem => (List.mem_append.1 mem).elim (first s) (others s)⟩

/-- A frame seen at a port was sent there. -/
theorem sent_of_seen {frames : List Octets} {sent : List Sent} {p : Nat} {f : Octets} (all : frames = framesBy p sent)
    (mem : f ∈ frames) : .frame p f ∈ sent := by
  subst all
  simp only [framesBy, List.mem_filterMap] at mem
  obtain ⟨s | s, mem, eq⟩ := mem
  · split at eq <;> simp_all
  · simp at eq

variable {D : Type} {rule : Rule R}

/-- The clock does not go back. -/
theorem ms_at (v : View R) (time : Instant) : v.ms ≤ (v.at time).ms := by
  unfold View.at
  split
  · simp only [View.ms, msOf]; omega
  · exact le_rfl

/-- Moves take no time. -/
theorem now_move {v after : View R} {out : List Sent} {now : Instant} (is : v.now = now)
    (move : Move rule v out after) : after.now = now := by
  cases move with
  | packet _ step => cases step <;> exact is
  | asks _ may => cases may <;> exact is
  | _ => exact is

/-- A run is its first call and the others. -/
theorem split {v : View R} {step : Call D R × Seen} {rest : List (Call D R × Seen)}
    (all : AllowsAll rule v (step :: rest)) :
    ∃ mid, Allows rule v step.1 step.2 mid ∧ AllowsAll rule mid rest := by
  cases all with
  | next one more => exact ⟨_, one, more⟩

/-! ## The octets -/

theorem byte_prefix {p f : Octets} (first : p <+: f) {i : Nat} (inside : i < p.length) : byte p i = byte f i := by
  obtain ⟨rest, rfl⟩ := first
  simp [byte, List.getElem?_append_left, inside]

instance (a : Octets) : Decidable (LinkLocal a) := inferInstanceAs (Decidable (_ ∨ _))

instance (a : Octets) : Decidable (Group a) := inferInstanceAs (Decidable (_ ∨ _))

instance (net : Octets) (n : Nat) (a : Octets) : Decidable (Covers net n a) := inferInstanceAs (Decidable (_ ∧ _))

/-- UDP over IPv4 without options, as long as it says. -/
structure Plain (g : Octets) : Prop where
  four : IsV4 g
  short : headerLength g = 20
  udp : byte g 9 = 17
  whole : pair g 2 = g.length
  long : 20 ≤ g.length

theorem plain_packet : Plain packet := by constructor <;> decide
theorem plain_spent : Plain spent := by constructor <;> decide
theorem plain_forged : Plain forged := by constructor <;> decide
theorem plain_far : Plain far := by constructor <;> decide

/-- A bare-IP port takes such a frame as it is. -/
theorem carries_eq {v : View R} {set : PortSet} {f p : Octets} (bare : set.device.medium = .Ip) (four_f : IsV4 f)
    (whole_f : pair f 2 = f.length) (carries : v.Carries set f p) : p = f := by
  obtain ⟨whole, first⟩ := carries
  simp only [bare] at first
  have some : 0 < p.length := by
    rcases p with _ | ⟨_, _⟩
    · simp [Whole, IsV4, byte] at whole
    · simp
  have four : IsV4 p := by rw [IsV4, byte_prefix first some]; exact four_f
  rw [Whole, ite_eq_left four] at whole
  have long : pair p 2 = pair f 2 := by
    rw [pair, pair, byte_prefix first (by omega), byte_prefix first (by omega)]
  exact first.eq_of_length (by rw [← whole.2.2, long, whole_f])

/-- `o` is `g`, or `g` a hop later. -/
structure Like (g o : Octets) : Prop where
  plain : Plain o
  source : source o = source g
  destination : destination o = destination g
  data : o.drop 20 = g.drop 20

/-- `o` is a message to the source of `g` that quotes only `g`. -/
structure About (g o : Octets) : Prop where
  four : IsV4 o
  short : headerLength o = 20
  icmp : byte o 9 = 1
  long : 20 ≤ o.length
  small : o.length ≤ 576
  dest : destination o = source g
  quotes : ∃ g', Like g g' ∧ o.drop 28 <+: g'

theorem list4 {l : Octets} (long : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, long with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- An IPv4 packet that the router writes has its message after twenty octets. -/
theorem written_kind {v : View R} {tos type code : Nat} {sum' me dest rest out : Octets}
    (packet : v.Packet4 tos me dest ([Wire.byte type, Wire.byte code] ++ sum' ++ rest) out)
    (four : me.length = 4 ∧ dest.length = 4) : part out 20 2 = [Wire.byte type, Wire.byte code] := by
  obtain ⟨_, _, two, _, rfl, rfl⟩ := packet
  simp [part, Wire.beBytes, List.drop_append, two, four]

/-- What the router writes about `k`, to its source: an IPv4 header of its own, and a message that quotes `quote`. -/
theorem about_message {v : View R} {g k me sum' rest quote out : Octets} {tos : Nat} {type code : U8} (like : Like g k)
    (me4 : me.length = (source k).length) (sum2' : sum'.length = 2) (rest4 : rest.length = 4) (quotes : quote <+: k)
    (small : out.length ≤ 576) (packet : v.Packet4 tos me (source k) ([type, code] ++ sum' ++ rest ++ quote) out) :
    About g out := by
  obtain ⟨sum, _, sum2, _, rfl, rfl⟩ := packet
  have four : (source k).length = 4 := by
    have := like.plain.long
    simp only [source, ite_eq_left like.plain.four, part, List.length_take, List.length_drop]
    omega
  obtain ⟨_, _, _, _, me_eq⟩ := list4 (me4.trans four)
  obtain ⟨_, _, _, _, rest_eq⟩ := list4 rest4
  obtain ⟨_, _, _, _, to_eq⟩ := list4 four
  obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 sum2
  obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 sum2'
  subst me_eq rest_eq
  have dest := to_eq ▸ like.source
  rw [to_eq] at small ⊢
  suffices v4 : IsV4 _ from ⟨v4, by rw [headerLength, ite_eq_left v4]; simp [byte],
    by simp [byte, Wire.beBytes], by simp [Wire.beBytes], small,
    by rw [destination, ite_eq_left v4, ← dest]; simp [part, Wire.beBytes],
    k, like, by simpa [Wire.beBytes] using quotes⟩
  simp [IsV4, byte]

theorem about_error {v : View R} {k : Kept} {g out : Octets} (like : Like g k.octets) (error : v.TellsError k out) :
    About g out := by
  obtain ⟨me, type, code, rest, quote, message, own, quotes, error⟩ := error
  rw [ite_eq_left like.plain.four] at error
  obtain ⟨kind, ⟨sum', sum2', rfl, _⟩, small, packet⟩ := error
  exact about_message like own.1 sum2' (by cases kind <;> rfl) quotes small packet

theorem about_redirect {v : View R} {k : Kept} {hop : Hop} {g out : Octets} (like : Like g k.octets)
    (better : v.TellsRedirect k hop out) : About g out := by
  obtain ⟨me, port, better, link, quote, message, own, quotes, _, _, same, redirect⟩ := better
  rw [ite_eq_left like.plain.four] at redirect
  obtain ⟨⟨sum', sum2', rfl, _⟩, small, packet⟩ := redirect
  have := like.plain.long
  exact about_message like own.1 sum2' (same.trans (by
    simp only [source, ite_eq_left like.plain.four, part, List.length_take, List.length_drop]; omega)) quotes small packet

theorem part_congr {o p : Octets} {i n : Nat} (same : ∀ j < n, byte o (i + j) = byte p (i + j)) (inO : i + n ≤ o.length)
    (inP : i + n ≤ p.length) : part o i n = part p i n := by
  refine List.ext_getElem (by simp [part]; omega) fun j short _ => ?_
  have inside : j < n := by simp [part] at short; omega
  have := same j inside
  simp only [byte, List.getD_eq_getElem o _ (by omega : i + j < _), List.getD_eq_getElem p _ (by omega : i + j < _)] at this
  simpa [part] using UScalar.eq_of_val_eq this

/-- Without options a packet keeps its destination. -/
theorem options_none {w : Option Writer} {later : Bool} {dest last after : Octets}
    (options : Options w later dest [] last after) : last = dest := by
  generalize none_eq : ([] : Octets) = before at options
  cases options <;> simp_all [IsOption]

/-- A packet without options that goes a hop is still the same packet, for the same destination. -/
theorem like_hopLess {w : Writer} {g p last out : Octets} (like : Like g p) (goes : HopLess w p last out) :
    Like g out := by
  cases goes with
  | v6 six => exact absurd like.plain.four six
  | @v4 header _ _ length same _ _ dest options =>
    have ⟨four, short, udp, whole, long⟩ := like.plain
    rw [short] at length
    have size : (header ++ body p).length = p.length := by simp [body, length, short]; omega
    have keeps {i : Nat} (inside : i < 16) (h8 : i ≠ 8) (h10 : i ≠ 10) (h11 : i ≠ 11) :
        byte (header ++ body p) i = byte p i :=
      (byte_prefix (List.prefix_append ..) (by omega)).symm.trans (same i inside h8 h10 h11)
    have v4 : IsV4 (header ++ body p) := (congrArg (· / 16) (keeps (i := 0) (by decide) (by decide) (by decide) (by decide))).trans four
    have last_eq : last = destination p := by
      rw [short, show part p 20 (20 - 20) = [] from by simp [part]] at options
      exact options_none options
    refine ⟨⟨v4, ?_, ?_, ?_, size ▸ long⟩, .trans ?_ like.source, .trans ?_ like.destination, .trans ?_ like.data⟩
    · rw [headerLength, ite_eq_left v4, keeps (by decide) (by decide) (by decide) (by decide)]
      simpa [headerLength, ite_eq_left four] using short
    · rw [keeps (by decide) (by decide) (by decide) (by decide), udp]
    · rw [pair, keeps (by decide) (by decide) (by decide) (by decide), keeps (by decide) (by decide) (by decide) (by decide),
        size, ← whole, pair]
    · rw [source, source, ite_eq_left v4, ite_eq_left four]
      exact part_congr (fun j inside => keeps (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · rw [← last_eq, ← dest, destination, ite_eq_left v4]
      simp [part, List.drop_append, length]
    · simp [body, short, ← length]

/-- What leaves at once of a packet of at most 576 octets is all of it. -/
theorem small_whole {o out : Octets} {mtu : Nat} {left : Option Nat} (small : o.length ≤ 576) (wide : 576 ≤ mtu)
    (piece : Piece o 0 mtu out left) : out = o ∧ left = none := by
  cases piece with
  | whole => exact ⟨rfl, rfl⟩
  | last _ later => exact absurd later (lt_irrefl _)
  | cut four _ big =>
    simp only [body, headerLength, ite_eq_left four, List.length_drop] at big
    omega

theorem About.whole {g o out : Octets} {mtu : Nat} {left : Option Nat} (about : About g o) (wide : 576 ≤ mtu)
    (piece : Piece o 0 mtu out left) : out = o ∧ left = none := small_whole about.small wide piece

/-- Every fragment of a packet names its protocol and its destination. -/
theorem piece_names {p out : Octets} {gone mtu : Nat} {left : Option Nat} (plain : Plain p)
    (piece : Piece p gone mtu out left) : byte out 9 = 17 ∧ part out 16 4 = destination p := by
  have ⟨four, short, udp, _, long⟩ := plain
  have dest : part p 16 4 = destination p := by rw [destination, ite_eq_left four]
  have fragment {header data : Octets} {size : Nat} {more : Bool} (written : Fragment p gone size more header) :
      byte (header ++ data) 9 = 17 ∧ part (header ++ data) 16 4 = destination p := by
    have length := written.length.trans short
    have same {i : Nat} (inside : i < 20) (kept : i ∉ [2, 3, 6, 7, 10, 11]) : byte (header ++ data) i = byte p i :=
      (byte_prefix (List.prefix_append ..) (by omega)).symm.trans (written.same i inside kept)
    exact ⟨(same (by decide) (by decide)).trans udp, dest ▸ part_congr
      (fun j inside => same (by omega) (by simp; omega)) (by simp; omega) (by omega)⟩
  cases piece with
  | whole => exact ⟨udp, dest⟩
  | last _ _ _ _ written => exact fragment written
  | cut _ _ _ _ _ _ written => exact fragment written

/-- Every port takes 576 octets, the most that a message of the router's has. -/
def Wide (v : View R) : Prop :=
  ∀ {p : Nat} {set : PortSet} {mtu : Usize}, v.At p set → set.device.ip_mtu = ok mtu → 576 ≤ mtu.val

/-! ## What is held -/

variable (came : List (Usize × Octets))

/-- The packet is one that came in, or a message about one. -/
inductive Known (k : Kept) : Prop where
  | itself {g : Usize × Octets} (mem : g ∈ came) (made : k.made = false) (like : Like g.2 k.octets) : Known k
  | about {g : Usize × Octets} (mem : g ∈ came) (made : k.made = true) (about : About g.2 k.octets) : Known k

/-- It goes where its destination was looked up to go, and no message of the router's was cut. -/
def Settled (k : Kept) : Prop :=
  match k.stage with
  | .goes stop found hop => hop = found ∧ stop = destination k.octets
  | .waits stop found hop gone _ => hop = found ∧ stop = destination k.octets ∧ (k.made = true → gone = 0)
  | _ => True

variable (random : fictionet_router.interface.LinkSecrets) (routes : List RouteBy)

/-- The router has the ports of all runs and these routes, and holds only such packets. -/
structure Sound (v : View R) : Prop where
  ports : v.ports = (ports random).map (·.map (·.2))
  routes : v.routes = routes
  coming : ∀ p, ∀ f ∈ v.coming p, ∃ q : Usize, (q, f) ∈ came
  written : v.written = none
  held : ∀ k ∈ v.held, Known came k ∧ Settled k

/-- What goes out is of such a packet, by the hop that the addresses and routes give its destination. -/
inductive Leaves : Sent → Prop where
  | frame {k : Kept} {v : View R} {q : Usize} {ip : fictionet_core.addresses.Address} {gone mtu : Nat} {f : Octets}
      {left : Option Nat} (known : Known came k) (whole : k.made = true → gone = 0) (wide : 576 ≤ mtu)
      (ports : v.ports = (ports random).map (·.map (·.2))) (routes : v.routes = routes)
      (way : v.Way k.source k.made (destination k.octets) (.Port q ip)) (piece : Piece k.octets gone mtu f left) :
      Leaves (.frame q.val f)
  | handed (p : Octets) : Leaves (.handed p)

/-! ## The moves -/

variable {came random routes} {v after : View Unit} {k : Kept} {out : List Sent}

/-- No port is an Ethernet one. -/
theorem bare (all : v.ports = (ports random).map (·.map (·.2))) {p : Nat} {set : PortSet} (at_ : v.At p set) :
    set.device.medium = .Ip := by
  rw [View.At, all] at at_
  rcases p with _ | _ | _ | p <;> simp [ports, portOn] at at_ <;> rw [← at_] <;> rfl

theorem wide_ports (all : v.ports = (ports random).map (·.map (·.2))) : Wide v := by
  intro p set mtu at_ link
  rw [View.At, all] at at_
  rcases p with _ | _ | _ | p <;> simp [ports, portOn] at at_ <;> subst at_ <;>
    simp [setOn, fictionet_stack.device.DeviceCapabilities.ip_mtu] at link <;> subst link <;> decide

theorem Known.short (known : Known came k) : IsV4 k.octets ∧ headerLength k.octets = 20 := by
  cases known with
  | itself _ _ like => exact ⟨like.plain.four, like.plain.short⟩
  | about _ _ about => exact ⟨about.four, about.short⟩

theorem Known.next (known : Known came k) {stop : Octets} (goes : v.Next k stop) : stop = destination k.octets := by
  unfold View.Next at goes
  split at goes
  · obtain ⟨_, options⟩ := goes
    rw [known.short.2, show part k.octets 20 (20 - 20) = [] from by simp [part]] at options
    exact options_none options
  · exact goes

theorem Known.same (known : Known came k) {k' : Kept} (octets : k'.octets = k.octets) (made : k'.made = k.made) :
    Known came k' := by
  cases known with
  | itself mem first like => exact .itself mem (made.trans first) (octets ▸ like)
  | about mem first about => exact .about mem (made.trans first) (octets ▸ about)

theorem Known.message (known : Known came k) (first : k.made = false) {now : Instant} {out : Octets}
    (about : ∀ {g}, Like g k.octets → About g out) : Known came (k.message now out) := by
  cases known with
  | itself mem _ like => exact .about mem rfl (about like)
  | about _ made => simp [first] at made

theorem Known.leaves (known : Known came k) {hop : Hop} {octets : Octets} (leaves : v.Leaves k hop octets)
    (stage : Stage) : Known came { k with octets, stage } ∧ destination octets = destination k.octets := by
  unfold View.Leaves at leaves
  split at leaves
  case isFalse => exact ⟨known.same leaves rfl, congrArg destination leaves⟩
  case isTrue passes =>
    obtain ⟨_, _, goes⟩ := leaves
    cases known with
    | itself mem made like =>
      have later := like_hopLess like goes
      exact ⟨.itself mem made later, later.destination.trans like.destination.symm⟩
    | about _ made => simp [passes.1.1] at made

/-- A step of a router whose rule changes nothing keeps its packets known. -/
theorem Known.step (wide : Wide v) (known : Known came k) (settled : Settled k) {new : List Kept}
    (step : Step asRouted v k out new after) : ∀ k' ∈ new, Known came k' ∧ Settled k' := by
  cases step with
  | received _ shows answer written =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
    rw [← answer, shows.changed] at written
    exact List.forall_mem_singleton.2 ⟨known.same written rfl, trivial⟩
  | routed _ shows goes _ answer written =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
    obtain ⟨rfl, rfl⟩ := answer
    rw [shows.changed] at written
    exact List.forall_mem_singleton.2 ⟨known.same written rfl, rfl, (known.next goes).trans (congrArg _ written.symm)⟩
  | notReceived _ _ answer => simp [asRouted] at answer
  | notRouted _ _ _ _ answer => simp [asRouted] at answer
  | drops | hands | cantReceive | cantRoute => simp
  | tells may error => simpa [Settled, Kept.message] using known.message may.first (about_error · error)
  | replies first _ reply =>
    obtain ⟨_, _, reply⟩ := reply
    cases known with
    | itself _ _ like => simp [like.plain.four, like.plain.udp] at reply
    | about _ made => simp [first] at made
  | @waits octets stop found hop redirect stage leaves better =>
    have ⟨later, dest⟩ := known.leaves leaves (.waits stop found hop 0 false)
    rw [Settled, stage] at settled
    simp only [List.mem_cons, List.mem_map, Option.mem_toList]
    rintro _ (rfl | ⟨out, mem, rfl⟩)
    · exact ⟨later, settled.1, dest ▸ settled.2, fun _ => rfl⟩
    · exact ⟨known.message (better _ mem).1.first (about_redirect · (better _ mem).2), trivial⟩
  | looks stage =>
    rw [Settled, stage] at settled
    exact List.forall_mem_singleton.2 ⟨known.same rfl rfl, settled⟩
  | sends stage _ at_ link piece =>
    rw [Settled, stage] at settled
    simp only [List.mem_map, Option.mem_toList]
    rintro _ ⟨more, mem, rfl⟩
    refine ⟨known.same rfl rfl, settled.1, settled.2.1, fun made => ?_⟩
    cases known with
    | itself _ notMade => simp [notMade] at made
    | about _ _ about => simp [(about.whole (wide at_ link) (settled.2.2 made ▸ piece)).2] at mem

/-- What goes out in it is known too. -/
theorem Known.sent (sound : Sound came random routes v) (known : Known came k) (settled : Settled k) {new : List Kept}
    (step : Step asRouted v k out new after) : ∀ s ∈ out, Leaves (R := Unit) came random routes s := by
  cases step with
  | sends stage still port link piece frame =>
    rw [Settled, stage] at settled
    obtain ⟨rfl, rfl, whole⟩ := settled
    obtain ⟨set, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
    case inr => simp [PortSet.Station, bare sound.ports at_] at station
    simpa using .frame known whole (wide_ports sound.ports port link) sound.ports sound.routes still piece
  | hands => simpa using .handed _
  | _ => simp

/-- So does every move. -/
theorem Sound.move (plain : ∀ g ∈ came, Plain g.2) (sound : Sound came random routes v)
    (move : Move asRouted v out after) :
    Sound came random routes after ∧ ∀ s ∈ out, Leaves (R := Unit) came random routes s := by
  cases move with
  | @reads port f more set packet next at_ carries =>
    obtain ⟨q, mem⟩ := sound.coming port.val f (next ▸ List.mem_cons_self)
    refine ⟨{ sound with coming := fun p f' mem' => ?_, held := ?_ }, by simp⟩
    · by_cases same : p = port.val
      · subst same
        exact sound.coming port.val f' (next ▸ List.mem_cons_of_mem _ (by simpa using mem'))
      · exact sound.coming p f' (by simpa [same] using mem')
    · simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro _ (held | ⟨p, some, rfl⟩)
      · exact sound.held _ held
      · obtain rfl := carries_eq (bare sound.ports at_) (plain _ mem).four (plain _ mem).whole (carries p some)
        exact ⟨.itself mem rfl ⟨plain _ mem, rfl, rfl, rfl⟩, trivial⟩
  | @packet _ before rest new k _ held step =>
    have others {x : Kept} (mem : x ∈ v.held) := sound.held x mem
    have ⟨known, settled⟩ := others (x := k) (by simp [held])
    have fresh := known.step (wide_ports sound.ports) settled step
    have sent := known.sent sound settled step
    have all : ∀ x ∈ before ++ new ++ rest, Known came x ∧ Settled x := by
      simp only [List.mem_append]
      rintro x ((mem | mem) | mem)
      · exact others (by simp [held, mem])
      · exact fresh x mem
      · exact others (by simp [held, mem])
    exact ⟨by cases step <;> exact { sound with held := all }, sent⟩
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [bare sound.ports at_] at station
  | ends => exact ⟨{ sound with }, by simp⟩

/-! ## The calls -/

theorem start_sound (random : fictionet_router.interface.LinkSecrets) (came : List (Usize × Octets)) (routes : List RouteBy) :
    Sound came random routes (View.start (ports random) routes ()) :=
  ⟨rfl, rfl, by simp [View.start], rfl, by simp [View.start]⟩

/-- A poll begins with what was known, when it reads such packets. -/
theorem Sound.begin (sound : Sound came random routes v) {arrived went : List (Usize × Octets)} (all : arrived ⊆ came) :
    Sound came random routes (v.begin (polled arrived went).2 (polled arrived went).1) := by
  refine ⟨?_, ?_, fun p f mem => ?_, rfl, ?_⟩
  · simp only [polled, View.begin, View.at]; split <;> exact sound.ports
  · simp only [polled, View.begin, View.at]; split <;> exact sound.routes
  · simp only [polled, View.begin, at_, List.mem_filterMap] at mem
    obtain ⟨g, mem, eq⟩ := mem
    split at eq <;> simp_all
    exact ⟨g.1, eq ▸ all mem⟩
  · simp only [polled, View.begin, View.at]; split <;> exact sound.held

/-- All that goes out in a poll is known, and by its hop. -/
theorem Sound.poll (plain : ∀ g ∈ came, Plain g.2) (sound : Sound came random routes v)
    {arrived went : List (Usize × Octets)} (all : arrived ⊆ came)
    (one : Allows asRouted v (polled arrived went).1 (polled arrived went).2 after) :
    Sound came random routes after ∧ ∀ f ∈ went, Leaves (R := Unit) came random routes (.frame f.1.val f.2) := by
  obtain ⟨sent, seen, _, moves, _⟩ := one
  have ⟨last, fine⟩ := moves_keep (fun sound move => Sound.move plain sound move) moves (sound.begin all)
  exact ⟨last, fun f mem => fine _ (sent_of_seen (seen f.1.val) (by simpa [polled, at_] using ⟨f.1, mem, rfl⟩))⟩

/-- What went out by a port has its way there. -/
theorem Leaves.way {q : Nat} {f : Octets} (leaves : Leaves (R := R) came random routes (.frame q f)) :
    ∃ (v : View R) (source : Origin) (made : Bool) (port : Usize) (ip : fictionet_core.addresses.Address),
      v.ports = (ports random).map (·.map (·.2)) ∧ v.routes = routes ∧ port.val = q ∧
      v.Way source made (part f 16 4) (.Port port ip) := by
  cases leaves with
  | @frame k v q ip gone mtu _ left known whole wide ports routes way piece =>
    refine ⟨v, k.source, k.made, q, ip, ports, routes, rfl, ?_⟩
    cases known with
    | itself _ _ like => exact (piece_names like.plain piece).2 ▸ way
    | about _ made about =>
      obtain rfl := whole made
      rw [(about.whole wide piece).1]
      rwa [destination, ite_eq_left about.four] at way

/-- What went out and is no UDP is a message about a packet that came in. -/
theorem Leaves.about {q : Nat} {f : Octets} (leaves : Leaves (R := R) came random routes (.frame q f))
    (message : byte f 9 ≠ 17) : ∃ g ∈ came, About g.2 f := by
  cases leaves with
  | frame known whole wide _ _ _ piece =>
    cases known with
    | itself _ _ like => exact absurd (piece_names like.plain piece).1 message
    | about mem made about =>
      obtain rfl := whole made
      exact ⟨_, mem, (about.whole wide piece).1 ▸ about⟩

/-- A way out of a port leads by its network or by a route. -/
theorem way_out {v : View R} (all : v.ports = (ports random).map (·.map (·.2))) {source : Origin} {made : Bool} {a : Octets}
    {port : Usize} {ip : fictionet_core.addresses.Address} (wide : ¬ LinkLocal a) (way : v.Way source made a (.Port port ip)) :
    (∃ net ∈ [0#u8, 1#u8, 2#u8], port.val = net.val ∧ Covers [10#u8, 0#u8, net, 1#u8] 24 a) ∨
      ∃ r ∈ v.routes, port.val = r.1.val := by
  cases way with
  | back _ link _ => exact absurd link wide
  | near _ net _ _ _ out =>
    obtain ⟨_, ⟨set, at_, own, mem, rfl, rfl⟩, covers⟩ := net
    obtain ⟨_, _, eq, rfl, _⟩ := out
    cases eq
    rw [View.At, all] at at_
    revert at_
    generalize port.val = p
    rcases p with _ | _ | _ | p <;> simp only [ports, portOn] <;> intro at_ <;> simp at at_ <;> subst at_ <;>
      simp only [setOn, List.mem_singleton] at mem <;> subst mem
    · exact .inl ⟨0#u8, by simp, rfl, covers⟩
    · exact .inl ⟨1#u8, by simp, rfl, covers⟩
    · exact .inl ⟨2#u8, by simp, rfl, covers⟩
  | route _ best _ _ out | broadcast _ best _ out | groupRoute _ best _ out =>
    obtain ⟨_, _, eq, same, _⟩ := out
    cases eq
    exact .inr ⟨_, best.1.1, same⟩

end RouterAccept.Planted
