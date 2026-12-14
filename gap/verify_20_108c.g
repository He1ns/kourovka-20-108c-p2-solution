LoadPackage("smallgrp");
LoadPackage("autpgrp");

IsPowerOfTwo := function(t)
  return (t = 1) or (Set(Factors(t)) = [2]);
end;

BuildHol := function(G)
  local elems, n, R, aut, autGens, permAutGens, Hol;
  elems := AsList(G);
  n := Length(elems);
  R := Image(ActionHomomorphism(G, elems, OnRight));
  aut := AutomorphismGroup(G);
  autGens := GeneratorsOfGroup(aut);
  permAutGens := List(autGens, alpha ->
    PermList(List(elems, x -> Position(elems, Image(alpha, x))))
  );
  Hol := Group(Concatenation([()], GeneratorsOfGroup(R), permAutGens));
  if Size(Hol) <> n * Size(aut) then
    Error("BuildHol size mismatch!");
  fi;
  return rec(R := R, Hol := Hol, AutSize := Size(aut));
end;

CountTSizeByNormalSubgroups := function(G, Hol)
  local n, idG, ns, good;
  n := Size(G);
  idG := IdSmallGroup(G);
  ns := NormalSubgroups(Hol);
  good := Filtered(ns, N ->
    Size(N) = n and IsTransitive(N, [1..n]) and IdSmallGroup(N) = idG
  );
  return Length(good);
end;

# --- 双线性坐标工具：将 (a_1..a_n, c_1..c_m) in F2^n x F2^m 编码为 1..2^(n+m) ---
BitsToIdx := function(a, c)
  local res, p, x;
  res := 0;
  p := 1;
  for x in a do
    res := res + (x mod 2) * p;
    p := p * 2;
  od;
  for x in c do
    res := res + (x mod 2) * p;
    p := p * 2;
  od;
  return res + 1;
end;

IdxToBits := function(idx, n, m)
  local v, a, c, i;
  v := idx - 1;
  a := [];
  for i in [1..n] do
    Add(a, v mod 2);
    v := QuoInt(v, 2);
  od;
  c := [];
  for i in [1..m] do
    Add(c, v mod 2);
    v := QuoInt(v, 2);
  od;
  return rec(a := a, c := c);
end;

BuildBilinRegular := function(n, m, betaFunc)
  local N, bitsList, gens, k, b, c0, permList, i, cur, be, a2, c2, R;
  N := 2^(n + m);
  bitsList := List([1..N], i -> IdxToBits(i, n, m));
  c0 := List([1..m], j -> 0);
  gens := [];
  for k in [1..n] do
    b := List([1..n], j -> 0);
    b[k] := 1;
    permList := List([1..N], function(i)
      local cur, be, a2, c2;
      cur := bitsList[i];
      be := betaFunc(cur.a, b);
      a2 := List([1..n], j -> (cur.a[j] + b[j]) mod 2);
      c2 := List([1..m], j -> (cur.c[j] + be[j]) mod 2);
      return BitsToIdx(a2, c2);
    end);
    Add(gens, PermList(permList));
  od;
  R := Group(gens);
  if Size(R) <> N then
    Error("BuildBilinRegular: generators did not generate full group of order ", N);
  fi;
  return rec(R := R, bitsList := bitsList, N := N);
end;

BuildAutCGens := function(n, m, bitsList)
  local N, gens, p, q, permList;
  N := Length(bitsList);
  gens := [];
  for p in [1..n] do
    for q in [1..m] do
      permList := List([1..N], function(i)
        local cur, c2;
        cur := bitsList[i];
        c2 := ShallowCopy(cur.c);
        c2[q] := (c2[q] + cur.a[p]) mod 2;
        return BitsToIdx(cur.a, c2);
      end);
      Add(gens, PermList(permList));
    od;
  od;
  return gens;
end;

BuildLinearPermA := function(A, n, m, bitsList)
  local N, permList;
  N := Length(bitsList);
  permList := List([1..N], function(i)
    local cur, a2, r, j, s;
    cur := bitsList[i];
    a2 := [];
    for r in [1..n] do
      s := 0;
      for j in [1..n] do
        s := s + A[r][j] * cur.a[j];
      od;
      Add(a2, s mod 2);
    od;
    return BitsToIdx(a2, cur.c);
  end);
  return PermList(permList);
end;

NormalizesGroup := function(H, theta)
  return ForAll(GeneratorsOfGroup(H), g -> (g^theta) in H);
end;

OrderModGroup := function(H, theta)
  local k, cur;
  cur := ();
  for k in [1..Order(theta)] do
    cur := cur * theta;
    if cur in H then
      return k;
    fi;
  od;
  return -1;
end;

Print("============================================================\n");
Print("TASK 1: G32 Identification, |Aut(G32)|, and T(G32) ~= S4\n");
Print("============================================================\n");
F := FreeGroup("a", "b", "t");
a := F.1; b := F.2; t := F.3;
G32_fp := F / [a^4, b^4, t^2, Comm(a, b), t*a*t*(a*b^2)^-1, t*b*t*(a^2*b^3)^-1];
G32 := Image(IsomorphismPcGroup(Image(IsomorphismPermGroup(G32_fp))));
idG32 := IdSmallGroup(G32);
hol32_rec := BuildHol(G32);
NHol32 := Normalizer(SymmetricGroup(32), hol32_rec.Hol);
T32 := NHol32 / hol32_rec.Hol;
Print("Size(G32) = ", Size(G32), "\n");
Print("GAP_ID_G32 = ", idG32, "\n");
Print("StructureDescription(G32) = ", StructureDescription(G32), "\n");
Print("|Aut(G32)| = ", hol32_rec.AutSize, " (expected 192)\n");
Print("|T(G32)| = ", Size(T32), " (expected 24)\n");
Print("StructureDescription(T(G32)) = ", StructureDescription(T32), " (expected S4)\n");
Print("Cross-check by NormalSubgroups = ", CountTSizeByNormalSubgroups(G32, hol32_rec.Hol), "\n");

Print("\n============================================================\n");
Print("TASK 2: Exhaustive check of all 22 2-groups of order <= 16\n");
Print("============================================================\n");
allLe16PowerOf2 := true;
maxTLe16 := 1;
for ord in [2, 4, 8, 16] do
  for i in [1..NrSmallGroups(ord)] do
    G := SmallGroup(ord, i);
    hrec := BuildHol(G);
    tCount := CountTSizeByNormalSubgroups(G, hrec.Hol);
    NHol := Normalizer(SymmetricGroup(ord), hrec.Hol);
    tIdx := Index(NHol, hrec.Hol);
    if tCount <> tIdx then
      Error("Mismatch on SmallGroup(", ord, ",", i, "): ", tCount, " vs ", tIdx);
    fi;
    if tIdx > maxTLe16 then maxTLe16 := tIdx; fi;
    if not IsPowerOfTwo(tIdx) then allLe16PowerOf2 := false; fi;
    Print("SmallGroup(", ord, ", ", i, "): |Aut|=", hrec.AutSize,
          ", |T(G)|=", tIdx, ", T(G)=", StructureDescription(NHol / hrec.Hol), "\n");
  od;
od;
Print("ALL_LE16_POWER_OF_2 = ", allLe16PowerOf2, ", MAX_T_LE16 = ", maxTLe16, "\n");

Print("\n============================================================\n");
Print("TASK 3: Exhaustive census of all 51 groups of order 32\n");
Print("============================================================\n");
odd32List := [];
for i in [1..51] do
  G := SmallGroup(32, i);
  hrec := BuildHol(G);
  if i in [9, 25] then
    NHol := Normalizer(SymmetricGroup(32), hrec.Hol);
    tSize := Index(NHol, hrec.Hol);
    Print("[FALLBACK] SmallGroup(32, ", i, "): NormalSubgroups exceeded 30 s; used Normalizer/Index\n");
  else
    tSize := CountTSizeByNormalSubgroups(G, hrec.Hol);
  fi;
  isPow2 := IsPowerOfTwo(tSize);
  if not isPow2 then
    NHol := Normalizer(SymmetricGroup(32), hrec.Hol);
    tDesc := StructureDescription(NHol / hrec.Hol);
    Add(odd32List, [i, tSize, tDesc]);
    Print(">>> ODD PRIME HIT: SmallGroup(32, ", i, "): |Aut|=", hrec.AutSize,
          ", |T(G)|=", tSize, ", T(G)=", tDesc, "\n");
  else
    Print("SmallGroup(32, ", i, "): |Aut|=", hrec.AutSize, ", |T(G)|=", tSize, "\n");
  fi;
od;
Print("GAP_ORDER_32_LIST = ", odd32List, "\n");

Print("\n============================================================\n");
Print("TASK 4: G64 Identification, |Aut(G64)| = 512, and order-3 theta\n");
Print("============================================================\n");
beta64 := function(a, b)
  return [
    (a[2]*b[1] + a[3]*b[1] + a[4]*b[3] + a[2]*b[2] + a[4]*b[4]) mod 2,
    (a[3]*b[1] + a[2]*b[2]) mod 2
  ];
end;
rec64 := BuildBilinRegular(4, 2, beta64);
R64 := rec64.R;
iso64 := IsomorphismPcGroup(R64);
P64 := Image(iso64);
idG64 := IdSmallGroup(P64);
aut64 := AutomorphismGroup(P64);
elemsR64 := AsList(R64);
idxToR64 := List([1..64], i -> First(elemsR64, r -> 1^r = i));
permAut64 := List(GeneratorsOfGroup(aut64), alpha ->
  PermList(List([1..64], i ->
    1^PreImagesRepresentative(iso64, Image(alpha, Image(iso64, idxToR64[i])))
  ))
);
Hol64 := Group(Concatenation(GeneratorsOfGroup(R64), permAut64));
A3_64 := [
  [0,1,0,0],
  [1,1,0,0],
  [0,0,1,0],
  [0,0,0,1]
];
theta64 := BuildLinearPermA(A3_64, 4, 2, rec64.bitsList);
Print("GAP_ID_G64 = ", idG64, "\n");
Print("|Aut(G64)| = ", Size(aut64), " (expected 512)\n");
Print("|Hol(G64)| = ", Size(Hol64), " (expected 32768)\n");
Print("Order(theta64) = ", Order(theta64), " (expected 3)\n");
Print("theta64 normalizes Hol(G64) = ", NormalizesGroup(Hol64, theta64), " (expected true)\n");
Print("Order of theta64 mod Hol(G64) = ", OrderModGroup(Hol64, theta64), " (expected 3)\n");

Print("\n============================================================\n");
Print("TASK 5: Path-graph groups P4 (order 128) and P5 (order 512)\n");
Print("============================================================\n");
MakePathBeta := function(n)
  return function(a, b)
    local res, k, v;
    res := [];
    for k in [1..n-1] do
      v := a[k+1]*b[k];
      if k <= n-2 then
        v := v + a[k+2]*b[k+2];
      fi;
      Add(res, v mod 2);
    od;
    return res;
  end;
end;

# --- P4 (n=4, order 128) ---
recP4 := BuildBilinRegular(4, 3, MakePathBeta(4));
P4_pc := Image(IsomorphismPcGroup(recP4.R));
idP4 := IdSmallGroup(P4_pc);
autP4_size := Size(AutomorphismGroup(P4_pc));
autcP4 := BuildAutCGens(4, 3, recP4.bitsList);
HolP4 := Group(Concatenation(GeneratorsOfGroup(recP4.R), autcP4));
A5 := [
  [0,0,0,1],
  [1,0,0,1],
  [0,1,0,1],
  [0,0,1,1]
];
A7 := [
  [0,0,1,0],
  [1,0,1,0],
  [0,1,0,0],
  [0,0,0,1]
];
thetaP4_5 := BuildLinearPermA(A5, 4, 3, recP4.bitsList);
thetaP4_7 := BuildLinearPermA(A7, 4, 3, recP4.bitsList);
Print("GAP_ID_P4 = ", idP4, "\n");
Print("|Aut(P4)| = ", autP4_size, " (expected 4096)\n");
Print("|Hol(P4)| = ", Size(HolP4), " (expected 524288)\n");
Print("P4 theta_5: ord=", Order(thetaP4_5),
      ", norm=", NormalizesGroup(HolP4, thetaP4_5),
      ", ord_mod_Hol=", OrderModGroup(HolP4, thetaP4_5), "\n");
Print("P4 theta_7: ord=", Order(thetaP4_7),
      ", norm=", NormalizesGroup(HolP4, thetaP4_7),
      ", ord_mod_Hol=", OrderModGroup(HolP4, thetaP4_7), "\n");

# --- P5 (n=5, order 512; do NOT call IdSmallGroup) ---
recP5 := BuildBilinRegular(5, 4, MakePathBeta(5));
autcP5 := BuildAutCGens(5, 4, recP5.bitsList);
HolP5 := Group(Concatenation(GeneratorsOfGroup(recP5.R), autcP5));
A31 := [
  [0,0,0,0,1],
  [1,0,0,0,0],
  [0,1,0,0,1],
  [0,0,1,0,0],
  [0,0,0,1,0]
];
thetaP5_31 := BuildLinearPermA(A31, 5, 4, recP5.bitsList);
Print("|P5| = ", Size(recP5.R), " (expected 512)\n");
Print("|Hol(P5)| = ", Size(HolP5), " (expected 536870912)\n");
Print("P5 theta_31: ord=", Order(thetaP5_31),
      ", norm=", NormalizesGroup(HolP5, thetaP5_31),
      ", ord_mod_Hol=", OrderModGroup(HolP5, thetaP5_31), "\n");

Print("\n==================== PLACEHOLDER SUMMARY ====================\n");
Print("[GAP_ID_G32]            = ", idG32, "\n");
Print("[GAP_ID_G64]            = ", idG64, "\n");
Print("[GAP_ID_P4]             = ", idP4, "\n");
Print("[GAP_ORDER_LE16_RESULT] = all_power_of_2=", allLe16PowerOf2, ", max_|T(G)|=", maxTLe16, "\n");
Print("[GAP_ORDER_32_LIST]     = ", odd32List, "\n");
Print("=============================================================\n");
QUIT;
