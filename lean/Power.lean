import Edges

/-! Completeness of finite separating tests for both polarities. At a
    positive node the recipient may demand additional replies. At a
    negative node the recipient may demand additional filings. -/
set_option warningAsError true

namespace PrecedentLean.Language
open CapturePolicy PrecedentGames
variable {α ι : Type} [DecidableEq α] (G : Game α)
variable (Y X : Position α ι)

def Sim (v : Bool) : Nat → Position α ι → Position α ι → Prop
  | 0, y, x => done G y = v → done G x = v
  | m+1, y, x =>
    if v then
      done G x = true ∨ (done G y = false ∧ ∀ f ∈ G.P, winning G y f m →
        legal G x f = true ∧ ∀ r ∈ obs G x f, r ∈ obs G y f ∧
          Sim v m (step G y f r) (step G x f r))
    else
      signAt G y (m+1) = true ∨ (done G x = false ∧ ∀ f ∈ G.P, legal G x f = true →
        legal G y f = true ∧ ∀ r ∈ obs G y f, signAt G (step G y f r) m = true ∨
          (r ∈ obs G x f ∧ Sim v m (step G y f r) (step G x f r)))

theorem transfer (v : Bool) (h : Nat) (sim : Sim G v h Y X) :
    ∀ a, run G Y v h a = true → run G X v h a = true := by
  induction h generalizing Y X with
  | zero =>
    intro a
    simpa only [run_iff,Sim] using sim
  | succ n ih =>
    intro a pass
    cases v with
    | true =>
      rw [pos] at pass ⊢
      simp only [Sim,ite_true] at sim
      rcases sim with doneX | ⟨liveY,all⟩
      · exact Or.inl doneX
      rcases pass with doneY | ⟨f,hf,ok,rows⟩
      · simp [liveY] at doneY
      have win : winning G Y f n := by
        refine ⟨ok,?_⟩
        intro r hr
        obtain ⟨b,_,yes⟩ := rows r hr
        exact valid G _ true n b yes
      obtain ⟨okX,replies⟩ := all f hf win
      refine Or.inr ⟨f,hf,okX,?_⟩
      intro r hr
      obtain ⟨mem,rest⟩ := replies r hr
      obtain ⟨b,listed,yes⟩ := rows r mem
      exact ⟨b,listed,ih _ _ rest b yes⟩
    | false =>
      have lost := valid G Y false _ a pass
      rw [neg] at pass ⊢
      simp only [Sim,Bool.false_eq_true,ite_false,lost,false_or] at sim
      obtain ⟨liveX,all⟩ := sim
      refine ⟨liveX,?_⟩
      intro f hf ok
      obtain ⟨okY,replies⟩ := all f hf ok
      obtain ⟨r,hr,b,listed,yes⟩ := pass.2 f hf okY
      rcases replies r hr with win | ⟨mem,rest⟩
      · simp [valid G _ false n b yes] at win
      · exact ⟨r,mem,b,listed,ih _ _ rest b yes⟩

variable {n : Nat}

private theorem useRow (f : Filing α) (mem : f ∈ G.P) (ok : legal G Y f = true)
    (u : Case α → Advice α n)
    (each : ∀ r ∈ obs G Y f, run G (step G Y f r) true n (u r) = true) :
    run G Y true (n+1) (onlyRow G Y f u) = true := by
  apply (pos ..).mpr
  refine Or.inr ⟨f,mem,ok,?_⟩
  intro r hr
  exact ⟨u r,(onlyRow_iff ..).mpr ⟨rfl,hr,rfl⟩,each r hr⟩

private theorem readRow (live : done G X = false) (f : Filing α) (u : Case α → Advice α n)
    (pass : run G X true (n+1) (onlyRow G Y f u) = true) :
    legal G X f = true ∧ ∀ r ∈ obs G X f, r ∈ obs G Y f ∧
      run G (step G X f r) true n (u r) = true := by
  rcases (pos ..).mp pass with stop | ⟨g,_,ok,every⟩
  · simp [live] at stop
  obtain ⟨s,hs⟩ := someReply G X g live ok
  obtain ⟨c,hc,_⟩ := every s hs
  obtain ⟨rfl,_⟩ := (onlyRow_iff ..).mp hc
  refine ⟨ok,?_⟩
  intro r hr
  obtain ⟨b,hb,yes⟩ := every r hr
  obtain ⟨_,mem,rfl⟩ := (onlyRow_iff ..).mp hb
  exact ⟨mem,yes⟩

private theorem missing (f : Filing α) (lost : signAt G Y (n+1) = false)
    (g : Filing α) (hg : g ∈ G.P) (ok : legal G Y g = true) (ne : g ≠ f) :
    ∃ r ∈ obs G Y g, ∃ b, Has (without G Y f n) g r b ∧
      run G (step G Y g r) false n b = true := by
  have all := (neg ..).mp (completeTree G Y false _ lost)
  obtain ⟨r,hr,b,_,yes⟩ := all.2 g hg ok
  exact ⟨r,hr,fill G Y g n r,(without_iff ..).mpr ⟨hg,ne,hr,rfl⟩,
    completeTree G _ false _ (valid G _ false n b yes)⟩

private theorem useSingle (f : Filing α) (lost : signAt G Y (n+1) = false)
    (r : Case α) (hr : r ∈ obs G Y f) (b : Advice α n)
    (pass : run G (step G Y f r) false n b = true) :
    run G Y false (n+1) (single G Y f r b) = true := by
  apply (neg ..).mpr
  refine ⟨((neg ..).mp (completeTree G Y false _ lost)).1,?_⟩
  intro g hg ok
  by_cases eq : g = f
  · subst g
    exact ⟨r,hr,b,(single_iff ..).mpr (.inl ⟨rfl,rfl,rfl⟩),pass⟩
  obtain ⟨s,hs,c,hc,yes⟩ := missing G Y f lost g hg ok eq
  exact ⟨s,hs,c,(single_iff ..).mpr (.inr hc),yes⟩

private theorem readSingle (f : Filing α) (hf : f ∈ G.P) (ok : legal G X f = true)
    (r : Case α) (b : Advice α n)
    (pass : run G X false (n+1) (single G Y f r b) = true) :
    r ∈ obs G X f ∧ run G (step G X f r) false n b = true := by
  obtain ⟨s,hs,c,hc,yes⟩ := ((neg ..).mp pass).2 f hf ok
  rcases (single_iff ..).mp hc with ⟨_,rfl,rfl⟩ | bad
  · exact ⟨hs,yes⟩
  obtain ⟨_,ne,_⟩ := (without_iff ..).mp bad
  exact (ne rfl).elim

theorem complete (v : Bool) (h : Nat)
    (tested : ∀ a ∈ tests G v h Y, run G Y v h a = true → run G X v h a = true) :
    Sim G v h Y X := by
  induction h generalizing Y X with
  | zero => simpa only [Sim,run_iff] using tested () (by simp [tests])
  | succ n ih =>
    cases v with
    | true =>
      simp only [Sim,ite_true]
      cases live : done G X with
      | true => exact .inl rfl
      | false =>
        right
        constructor
        · cases stop : done G Y with
          | false => rfl
          | true =>
            have pass := tested [] (by simp [tests]) ((pos ..).mpr (.inl stop))
            rcases (pos ..).mp pass with ended | ⟨f,_,ok,all⟩
            · simp [live] at ended
            obtain ⟨r,hr⟩ := someReply G X f live ok
            obtain ⟨_,⟨_,bad,_⟩,_⟩ := all r hr
            exact (List.not_mem_nil bad).elim
        intro f hf win
        obtain ⟨ok,each⟩ := win
        have full := useRow G Y f hf ok (fill G Y f n)
          (fun r hr ↦ completeTree G _ true n (each r hr))
        have pass := tested _ (by
          rw [tests]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨f,hf,by simp⟩))) full
        obtain ⟨okX,all⟩ := readRow G Y X live f (fill G Y f n) pass
        refine ⟨okX,?_⟩
        intro r hr
        obtain ⟨mem,_⟩ := all r hr
        refine ⟨mem,ih _ _ ?_⟩
        intro b hb yes
        let u := fun t ↦ if t = r then b else fill G Y f n t
        have ext := useRow G Y f hf ok u (by
          intro t ht
          by_cases eq : t = r
          · subst t
            simpa [u] using yes
          · simpa [u,eq,fill] using completeTree G _ true n (each t ht))
        have there : onlyRow G Y f u ∈ tests G true (n+1) Y := by
          rw [tests]
          apply List.mem_cons_of_mem
          apply List.mem_cons_of_mem
          refine List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ ?_⟩
          exact List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr ⟨b,hb,by simp [u]⟩⟩
        have atR := (readRow G Y X live f u (tested _ there ext)).2 r hr
        simpa [u] using atR.2
    | false =>
      simp only [Sim,Bool.false_eq_true,ite_false]
      cases lost : signAt G Y (n+1) with
      | true => exact .inl rfl
      | false =>
        have treeY := completeTree G Y false _ lost
        have treeX := tested _ (by simp [tests]) treeY
        refine .inr ⟨((neg ..).mp treeX).1,?_⟩
        intro f hf ok
        constructor
        · cases okY : legal G Y f with
          | true => rfl
          | false =>
            have refute : run G Y false (n+1) (without G Y f n) = true := by
              refine (neg ..).mpr ⟨((neg ..).mp treeY).1,?_⟩
              intro g hg legalG
              apply missing G Y f lost g hg legalG
              intro eq
              simp [eq,okY] at legalG
            have there : without G Y f n ∈ tests G false (n+1) Y := by
              rw [tests]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_flatMap.mpr ⟨f,hf,by simp⟩))
            obtain ⟨_,_,_,hit,_⟩ := ((neg ..).mp (tested _ there refute)).2 f hf ok
            obtain ⟨_,ne,_⟩ := (without_iff ..).mp hit
            exact (ne rfl).elim
        intro r hr
        cases child : signAt G (step G Y f r) n with
        | true => exact .inl rfl
        | false =>
          have force (b) (hb : b ∈ tests G false n (step G Y f r))
              (yes : run G (step G Y f r) false n b = true) :
              r ∈ obs G X f ∧ run G (step G X f r) false n b = true := by
            apply readSingle G Y X f hf ok r b
            refine tested _ ?_ (useSingle G Y f lost r hr b yes)
            rw [tests]
            apply List.mem_cons_of_mem
            apply List.mem_cons_of_mem
            refine List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ ?_⟩
            exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨b,hb,by simp⟩⟩
          have hit := force _ (by cases n <;> simp [tests,allTree,tree])
            (completeTree G _ false _ child)
          exact .inr ⟨hit.1,ih _ _ (fun b hb yes ↦ (force b hb yes).2)⟩

theorem exact_inclusion (v : Bool) (h : Nat) :
    Sim G v h Y X ↔ ∀ a, run G Y v h a = true → run G X v h a = true :=
  ⟨transfer G Y X v h,fun all ↦ complete G Y X v h fun a _ ↦ all a⟩

#print axioms transfer
#print axioms complete
#print axioms exact_inclusion

end PrecedentLean.Language
