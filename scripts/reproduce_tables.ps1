# Standalone Reviewer Reproducibility Script for Paper II:
# "Imaginary-Base Pole-Free Liouville Projections, Sharp-Cutoff Prime-Factor Races,
#  and Topological Monodromy Equivalences for GL(d) Automorphic L-Functions"
# Reproduces Tables 1, 2, and 3 from scratch in pure C# (.NET System.Numerics).

$code = @"
using System;
using System.Numerics;
using System.Collections.Generic;

public class Paper2Reproduce {
    static int Gcd(int a, int b) { while (b != 0) { int t = b; b = a % b; a = t; } return a; }

    static int ModPow(long b, int e, int m) {
        long res = 1; b %= m;
        while (e > 0) { if ((e & 1) != 0) res = (res * b) % m; b = (b * b) % m; e >>= 1; }
        return (int)res;
    }

    static int PrimitiveRoot(int p) {
        int phi = p - 1; var facs = new List<int>(); int tmp = phi;
        for (int d = 2; d * d <= tmp; d++) if (tmp % d == 0) { facs.Add(d); while (tmp % d == 0) tmp /= d; }
        if (tmp > 1) facs.Add(tmp);
        for (int g = 2; g < p; g++) {
            bool ok = true;
            foreach (int f in facs) if (ModPow(g, phi / f, p) == 1) { ok = false; break; }
            if (ok) return g;
        }
        return 2;
    }

    static double SmoothStep(double t) {
        if (t <= 0.0) return 0.0;
        if (t >= 1.0) return 1.0;
        double e1 = Math.Exp(-1.0 / t), e2 = Math.Exp(-1.0 / (1.0 - t));
        return e1 / (e1 + e2);
    }

    static double Phi0(double u) {
        if (u <= 1.0 / 3.0 || u >= 5.0 / 3.0) return 0.0;
        if (u < 2.0 / 3.0) return SmoothStep((u - 1.0 / 3.0) / (1.0 / 3.0));
        if (u > 4.0 / 3.0) return 1.0 - SmoothStep((u - 4.0 / 3.0) / (1.0 / 3.0));
        return 1.0;
    }

    static void FFT(Complex[] buf) {
        int n = buf.Length, j = 0;
        for (int i = 1; i < n; i++) {
            int bit = n >> 1;
            for (; (j & bit) != 0; bit >>= 1) j ^= bit;
            j ^= bit;
            if (i < j) { Complex tmp = buf[i]; buf[i] = buf[j]; buf[j] = tmp; }
        }
        for (int len = 2; len <= n; len <<= 1) {
            double ang = 2.0 * Math.PI / len;
            Complex wlen = new Complex(Math.Cos(ang), Math.Sin(ang));
            for (int i = 0; i < n; i += len) {
                Complex w = Complex.One; int half = len >> 1;
                for (int k = 0; k < half; k++) {
                    Complex u = buf[i + k], v = buf[i + k + half] * w;
                    buf[i + k] = u + v; buf[i + k + half] = u - v; w *= wlen;
                }
            }
        }
    }

    static double ComputeI3(double gamma) {
        int nSteps = 4000;
        double du = (1.0 / 3.0 - gamma) / nSteps, acc = 0.0;
        for (int i = 0; i < nSteps; i++) {
            double u = gamma + (i + 0.5) * du;
            acc += du * Math.Log((1.0 - 2.0 * u) / u) / (u * (1.0 - u));
        }
        return acc;
    }

    static Complex LChi3(Complex s) {
        int M = 4000;
        Complex acc = Complex.Zero;
        for (int m = 0; m < M; m++) acc += Complex.Pow(3.0 * m + 1.0, -s) - Complex.Pow(3.0 * m + 2.0, -s);
        Complex fM = Complex.Pow(3.0 * M + 1.0, -s) - Complex.Pow(3.0 * M + 2.0, -s);
        Complex intTail = (Complex.Pow(3.0 * M + 1.0, 1.0 - s) - Complex.Pow(3.0 * M + 2.0, 1.0 - s)) / (3.0 * (s - 1.0));
        Complex fpTail = 0.25 * s * (Complex.Pow(3.0 * M + 1.0, -s - 1.0) - Complex.Pow(3.0 * M + 2.0, -s - 1.0));
        return acc + intTail + 0.5 * fM + fpTail;
    }

    static BigInteger[] PolySquare(BigInteger[] a, int len) {
        BigInteger[] res = new BigInteger[len];
        for (int i = 0; i < len; i++) {
            if (a[i].IsZero) continue;
            if (2 * i < len) res[2 * i] += a[i] * a[i];
            int maxJ = len - 1 - i;
            for (int j = i + 1; j <= maxJ; j++) if (!a[j].IsZero) res[i + j] += 2 * a[i] * a[j];
        }
        return res;
    }

    public static void Run() {
        Console.WriteLine("=== Buchstab Constants Verification ===");
        Console.WriteLine(string.Format("alpha=4 (gamma=1/4): I3={0:F8}, 1-I3={1:F8}", ComputeI3(0.25), 1.0 - ComputeI3(0.25)));
        Console.WriteLine(string.Format("alpha=5 (gamma=1/5): I3={0:F8}, 1-I3={1:F8}", ComputeI3(0.20), 1.0 - ComputeI3(0.20)));

        int maxN = 200000;
        int[] spf = new int[maxN + 1];
        int[] bigOmega = new int[maxN + 1];
        bool[] isPrime = new bool[maxN + 1];
        for (int i = 2; i <= maxN; i++) {
            if (spf[i] == 0) {
                spf[i] = i; isPrime[i] = true;
                for (int j = i * 2; j <= maxN; j += i) if (spf[j] == 0) spf[j] = i;
            }
            bigOmega[i] = 1 + bigOmega[i / spf[i]];
        }

        Console.WriteLine("\n=== Reproducing Tables 1 & 2 (Goldbach Margins, Character Bounds, and High-Cutoff Circle Method) ===");
        foreach (int twoN in new int[] { 8000, 16000, 32000, 64000, 128000 }) {
            int N = twoN / 2;
            double y4 = Math.Pow(twoN, 0.25), y5 = Math.Pow(twoN, 0.20);
            int M5 = 0, M4 = 0, t1_4 = 0, t3_4 = 0;
            double g13 = 0.0, vandRecon = 0.0;
            for (int p = 3; p < twoN - 1; p += 2) {
                if (!isPrime[p]) continue;
                int comp = twoN - p;
                if (spf[comp] > y5) { M5++; g13 += Math.Pow(-1.0 / 3.0, bigOmega[comp]); }
                if (spf[comp] > y4) {
                    M4++;
                    int om = bigOmega[comp];
                    if (om == 1) t1_4++; else if (om == 3) t3_4++;
                    vandRecon += 0.5 * (1.0 + Math.Cos(0.5 * Math.PI * om) + Math.Sin(0.5 * Math.PI * om));
                }
            }
            double oldMargin = (-1.0 / 27.0) - (g13 / Math.Max(1, M5));
            double newMargin4 = (double)(t1_4 - t3_4) / Math.Max(1, M4);

            // Character bound check
            int Q = (int)Math.Floor(Math.Sqrt(twoN));
            int lim = (int)Math.Ceiling(5.0 * N / 3.0);
            var mList = new List<int>(); var wtList = new List<Complex>();
            for (int m = (int)y4 + 1; m <= lim; m++) {
                if (spf[m] <= y4) continue;
                double p0 = Phi0((double)m / N); if (p0 <= 0) continue;
                int om4 = bigOmega[m] & 3;
                Complex ip = (om4 == 1) ? Complex.ImaginaryOne : ((om4 == 2) ? -Complex.One : ((om4 == 3) ? -Complex.ImaginaryOne : Complex.One));
                mList.Add(m); wtList.Add(ip * p0);
            }
            double maxCharRatio = 0.0; int numChars = 0;
            for (int q = 3; q <= Q; q += 2) {
                if (!isPrime[q]) continue;
                Complex[] folded = new Complex[q];
                for (int idx = 0; idx < mList.Count; idx++) folded[mList[idx] % q] += wtList[idx];
                int g = PrimitiveRoot(q); int[] ind = new int[q]; int cur = 1;
                for (int e = 0; e < q - 1; e++) { ind[cur] = e; cur = (cur * g) % q; }
                for (int c = 1; c < q - 1; c++) {
                    numChars++; Complex sChi = Complex.Zero;
                    for (int a = 1; a < q; a++) {
                        double ang = 2.0 * Math.PI * ((long)c * ind[a] % (q - 1)) / (q - 1);
                        sChi += folded[a] * new Complex(Math.Cos(ang), Math.Sin(ang));
                    }
                    maxCharRatio = Math.Max(maxCharRatio, sChi.Magnitude / (Math.Sqrt(N) * Math.Log(twoN)));
                }
            }

            // Circle-method FFT
            int Mfft = 1; while (Mfft < 4 * twoN) Mfft <<= 1;
            int Q0 = Math.Max(6, (int)Math.Floor(Q / Math.Log(twoN)));
            bool[] isMaj = new bool[Mfft];
            for (int q = 1; q <= Q0; q++) {
                double bw = 1.0 / ((double)q * Q);
                for (int a = 0; a <= q; a++) {
                    if (a > 0 && a < q && Gcd(a, q) != 1) continue;
                    if ((a == 0 || a == q) && q > 1) continue;
                    int kLo = Math.Max(0, (int)Math.Ceiling((a / (double)q - bw) * Mfft));
                    int kHi = Math.Min(Mfft - 1, (int)Math.Floor((a / (double)q + bw) * Mfft));
                    for (int k = kLo; k <= kHi; k++) isMaj[k] = true;
                }
            }
            Complex[] bPrime = new Complex[Mfft], bImag = new Complex[Mfft], bOm3 = new Complex[Mfft];
            int cntOm3 = 0; double exT1 = 0, exT3 = 0;
            for (int m = 3; m <= lim; m++) {
                double p0 = Phi0((double)m / N); if (p0 <= 0) continue;
                if (isPrime[m]) bPrime[m] = new Complex(Math.Log(m) * p0, 0);
                if (spf[m] > y4) {
                    int om = bigOmega[m];
                    bImag[m] = ((om == 1) ? Complex.ImaginaryOne : ((om == 2) ? -Complex.One : -Complex.ImaginaryOne)) * p0;
                    if (om == 3) { bOm3[m] = new Complex(p0, 0); cntOm3++; }
                }
            }
            for (int p = 3; p <= lim; p += 2) {
                if (!isPrime[p]) continue;
                int comp = twoN - p;
                if (comp >= 3 && comp <= lim && spf[comp] > y4) {
                    double wt = Math.Log(p) * Phi0((double)p / N) * Phi0((double)comp / N);
                    if (bigOmega[comp] == 1) exT1 += wt; else if (bigOmega[comp] == 3) exT3 += wt;
                }
            }
            FFT(bPrime); FFT(bImag); FFT(bOm3);
            double majIm = 0, minIm = 0, supOm3 = 0, minOm3 = 0, da = 1.0 / Mfft;
            for (int k = 0; k < Mfft; k++) {
                double ang = -2.0 * Math.PI * ((long)twoN * k % Mfft) / Mfft;
                Complex ph = new Complex(Math.Cos(ang), Math.Sin(ang));
                double v = da * (bPrime[k] * bImag[k] * ph).Imaginary;
                if (isMaj[k]) majIm += v;
                else {
                    minIm += v;
                    supOm3 = Math.Max(supOm3, bOm3[k].Magnitude);
                    minOm3 += da * (bPrime[k] * (-Complex.ImaginaryOne * bOm3[k]) * ph).Imaginary;
                }
            }
            double sc = (double)N / Math.Log(twoN);
            Console.WriteLine(string.Format(
                "2N={0,6}: OldM={1:F4}, NewM={2:F4}, VandErr={3:E1} | Sig={4:F4}, Maj={5:F4}, Min={6:+0.0000;-0.0000} | #chi={7,5}, MaxChar={8:F4} | supOm3/N^(7/8)={9:F4}, MinOm3={10:+0.0000;-0.0000}",
                twoN, oldMargin, newMargin4, Math.Abs(vandRecon - t1_4), (exT1 - exT3) / sc, majIm / sc, minIm / sc,
                numChars, maxCharRatio, supOm3 / Math.Pow(N, 0.875), minOm3 / sc));
        }

        Console.WriteLine("\n=== Reproducing Table 3 (Zero Approach, Loop Monodromy, Mod-4 vs Mod-2 Race, and GL(2) Ramanujan Delta_12) ===");
        double cPhi0 = 0.0, duPhi = (4.0 / 3.0) / 10000.0;
        for (int iq = 0; iq < 10000; iq++) { double uq = 1.0 / 3.0 + (iq + 0.5) * duPhi, pv = Phi0(uq); cPhi0 += duPhi * pv * pv; }
        double c2Prod = 1.0;
        for (int p = 3; p <= maxN; p += 2) if (isPrime[p]) { double pm1 = p - 1.0; c2Prod *= 1.0 - 1.0 / (pm1 * pm1); }
        double s128k = 2.0 * c2Prod * (4.0 / 3.0);
        double pred128k = (1.0 - ComputeI3(0.25)) * s128k * cPhi0 * (Math.Log(128000.0) / Math.Log(64000.0));
        Console.WriteLine(string.Format("Table 1 2N=128000 Asymptotic Check: c_phi0={0:F6}, S(128000)={1:F6}, Pred={2:F4}", cPhi0, s128k, pred128k));

        double gamma1 = 8.0397371557;
        Complex rho1 = new Complex(0.5, gamma1);
        Complex rayPrev = LChi3(new Complex(2.0, gamma1));
        double rayArg = rayPrev.Phase, arg01 = 0.0, arg0008 = 0.0, pole01 = 0.0, pole0008 = 0.0;
        int nRay = 1874;
        for (int sr = 1; sr <= nRay; sr++) {
            double sig = 2.0 - 0.0008 * sr;
            Complex cur = LChi3(new Complex(sig, gamma1));
            rayArg += (cur / rayPrev).Phase;
            rayPrev = cur;
            if (sr == 1750) { arg01 = rayArg; pole01 = 1.0 / cur.Magnitude; }
            if (sr == nRay) { arg0008 = rayArg; pole0008 = 1.0 / cur.Magnitude; }
        }
        Console.WriteLine(string.Format("Zero Approach delta=0.1000->0.0008: |L^(-1)| = {0:F2} -> {1:F2} | |L^(+i)| = {2:F4} -> {3:F4}",
            pole01, pole0008, Math.Exp(-arg01), Math.Exp(-arg0008)));
        Complex prevL = LChi3(rho1 + 0.08);
        double contArg = prevL.Phase, contLog = Math.Log(prevL.Magnitude);
        for (int st = 1; st <= 400; st++) {
            double phi = 2.0 * Math.PI * st / 400.0;
            Complex curL = LChi3(rho1 + 0.08 * new Complex(Math.Cos(phi), Math.Sin(phi)));
            contArg += (curL / prevL).Phase; contLog = Math.Log(curL.Magnitude); prevL = curL;
        }
        Complex startLi = Complex.Exp(Complex.ImaginaryOne * new Complex(Math.Log(LChi3(rho1 + 0.08).Magnitude), LChi3(rho1 + 0.08).Phase));
        Complex endLi = Complex.Exp(Complex.ImaginaryOne * new Complex(contLog, contArg));
        Console.WriteLine(string.Format("Monodromy ratio = {0:F10} vs exp(-2pi) = {1:F10} (Err={2:E2})",
            (endLi / startLi).Real, Math.Exp(-2.0 * Math.PI), Math.Abs((endLi / startLi).Real - Math.Exp(-2.0 * Math.PI))));

        long r4 = 0, r2 = 0; double max4 = 0, max2 = 0;
        for (int n = 1; n <= maxN; n++) {
            int r3 = n % 3;
            if (r3 != 0) {
                int chi3 = (r3 == 1) ? 1 : -1; int om = bigOmega[n];
                if ((om & 1) == 1) r4 += chi3 * (((om & 3) == 1) ? 1 : -1);
                r2 += chi3 * (((om & 1) == 0) ? 1 : -1);
            }
            if (n >= 1000) { max4 = Math.Max(max4, Math.Abs(r4) / Math.Sqrt(n)); max2 = Math.Max(max2, Math.Abs(r2) / Math.Sqrt(n)); }
        }
        Console.WriteLine(string.Format("Twisted Race (1000..200000): Mod-4 Odd = {0:F4} vs Mod-2 Classical = {1:F4}", max4, max2));

        int Xgl2 = 8000;
        BigInteger[] b3 = new BigInteger[Xgl2];
        for (int k = 0; ; k++) { int idx = k * (k + 1) / 2; if (idx >= Xgl2) break; b3[idx] = new BigInteger(((k & 1) == 0 ? 1L : -1L) * (2L * k + 1L)); }
        BigInteger[] b24 = PolySquare(PolySquare(PolySquare(b3, Xgl2), Xgl2), Xgl2);
        Complex[] aImag = new Complex[Xgl2 + 1], aMob = new Complex[Xgl2 + 1];
        aImag[1] = Complex.One; aMob[1] = Complex.One;
        for (int p = 2; p <= Xgl2; p++) {
            if (!isPrime[p]) continue;
            double c = (double)b24[p - 1] / Math.Pow(p, 5.5);
            var gI = new List<Complex> { Complex.One };
            long pk = p; int k = 1;
            while (pk <= Xgl2) {
                Complex p1 = gI[k - 1], p2 = (k >= 2) ? gI[k - 2] : Complex.Zero;
                gI.Add(((new Complex(k - 1, 1.0) * c * p1) - (new Complex(k - 2, 2.0) * p2)) / (double)k);
                pk *= p; k++;
            }
            for (int m = 1; m * p <= Xgl2; m++) {
                if (m % p == 0) continue;
                long curPk = p; int exp = 1;
                while (m * curPk <= Xgl2) {
                    aImag[m * curPk] = aImag[m] * gI[exp];
                    aMob[m * curPk] = aMob[m] * ((exp == 1) ? new Complex(-c, 0) : ((exp == 2) ? Complex.One : Complex.Zero));
                    curPk *= p; exp++;
                }
            }
        }
        Complex sI = Complex.Zero, sM = Complex.Zero; double mI = 0, mM = 0;
        for (int n = 1; n <= Xgl2; n++) {
            sI += aImag[n]; sM += aMob[n];
            if (n >= 500) { mI = Math.Max(mI, sI.Magnitude / Math.Sqrt(n)); mM = Math.Max(mM, sM.Magnitude / Math.Sqrt(n)); }
        }
        Console.WriteLine(string.Format("GL(2) Ramanujan Delta_12 (500..8000): Imaginary = {0:F4} vs Mobius = {1:F4}", mI, mM));
    }
}
"@

Add-Type -TypeDefinition $code -Language CSharp -ReferencedAssemblies "System.Numerics.dll"
[Paper2Reproduce]::Run()
